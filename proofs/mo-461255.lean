import OMAStatements.S_mo_461255

namespace OMA.P_mo_461255
open OMA.S_mo_461255

theorem ns_zero (A : AbGroup) (k : Nat) : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsmul, ih, A.add_zero]

theorem ns_add (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a + b) x = A.add (nsmul A a x) (nsmul A b x) := by
  induction b with
  | zero => simp only [Nat.add_zero, nsmul, A.add_zero]
  | succ b ih => rw [← Nat.add_assoc, nsmul, nsmul, ih, A.add_assoc]

theorem ns_mul (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a * b) x = nsmul A a (nsmul A b x) := by
  induction a with
  | zero => simp only [Nat.zero_mul, nsmul]
  | succ a ih => rw [Nat.succ_mul, ns_add, ih, nsmul]

theorem hom_ns {A B : AbGroup} (f : AbHom A B) (k : Nat) (x : A.G) :
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => rw [nsmul, nsmul, f.map_add, ih]

theorem iso_tors {A B : AbGroup} (e : AbIso A B) (k : Nat)
    (h : ∀ y : B.G, nsmul B k y = B.zero) (x : A.G) : nsmul A k x = A.zero := by
  rw [← e.left_inv (nsmul A k x), hom_ns, h, e.invHom.map_zero]

theorem piKO_tors (e : Nat) (he : e % 8 = 1 ∨ e % 8 = 5) :
    ∀ y : (piKO e).G, nsmul (piKO e) 2 y = (piKO e).zero := by
  rcases he with h | h
  · have : piKO e = abZ2 := by unfold piKO; rw [h]; rfl
    rw [this]; intro y; cases y <;> rfl
  · have : piKO e = abZero := by unfold piKO; rw [h]; rfl
    rw [this]; intro y; rfl

theorem piKO_int (e : Nat) (he : e % 8 = 0 ∨ e % 8 = 4) : piKO e = abInt := by
  rcases he with h | h <;> (unfold piKO; rw [h]; rfl)

theorem ns_int (k : Nat) (t : Int) : nsmul abInt k t = (k : Int) * t := by
  induction k with
  | zero => exact (Int.zero_mul t).symm
  | succ k ih =>
    show abInt.add (nsmul abInt k t) t = _
    rw [ih]
    show (k : Int) * t + t = ((k + 1 : Nat) : Int) * t
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

end OMA.P_mo_461255

open OMA.S_mo_461255 OMA.P_mo_461255 in
/-- Skeletal induction: each sphere group is 2-torsion (Z/2 or 0 by Bott), so 2^j kills Q_j; the target is Z, torsion-free, so the map is 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_461255.main := by
  intro m n _ _ D f
  have tors : ∀ j, ∀ x : (D.KSpQ j).G, nsmul (D.KSpQ j) (2 ^ j) x = (D.KSpQ j).zero := by
    intro j
    induction j with
    | zero =>
      intro x
      show (D.KSpQ 0).add (D.KSpQ 0).zero x = _
      rw [(D.KSpQ 0).zero_add]
      exact D.base_zero x
    | succ j ih =>
      intro x
      have hy : (D.iMap j).toFun (nsmul _ (2 ^ j) x) = (D.KSpQ j).zero := by
        rw [hom_ns, ih]
      obtain ⟨s, hs⟩ := (D.cofib_exact j).2 _ hy
      have s2 : nsmul _ 2 s = _ :=
        iso_tors (D.sphere_bott _) 2 (piKO_tors _ (by omega)) s
      rw [Nat.pow_succ, Nat.mul_comm, ns_mul, ← hs, ← hom_ns, s2, (D.qMap j).map_zero]
  have eInt : piKO (4 * n + 2 + 6) = abInt := piKO_int _ (by omega)
  have iso : AbIso (D.KSpSphere (4 * n + 2)) abInt := eInt ▸ D.sphere_bott (4 * n + 2)
  refine ⟨tors _, ⟨iso⟩, fun x => ?_⟩
  have h1 : nsmul _ (2 ^ (n - m)) (f.toFun x) = (D.KSpSphere (4 * n + 2)).zero := by
    rw [← hom_ns, tors, f.map_zero]
  have h2 : iso.toHom.toFun (f.toFun x) = abInt.zero := by
    have h0 := congrArg iso.toHom.toFun h1
    rw [hom_ns, iso.toHom.map_zero] at h0
    have this : ((2 ^ (n - m) : Nat) : Int) * (show Int from iso.toHom.toFun (f.toFun x)) = 0 :=
      (ns_int _ _).symm.trans h0
    have hp : ((2 ^ (n - m) : Nat) : Int) ≠ 0 := by
      have : 0 < 2 ^ (n - m) := Nat.two_pow_pos _
      omega
    exact (Int.mul_eq_zero.mp this).resolve_left hp
  rw [← iso.left_inv (f.toFun x), h2]
  exact iso.invHom.map_zero
