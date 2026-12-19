import OMAStatements.S_mo_450443
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Use
open OMA.S_mo_450443

namespace OMA.P_mo_450443

theorem p1a (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (f : Fin (n + 3) → M.Carrier) :
    dlFace M n i (dlFace M (n + 1) j f) =
      dlFace M n ⟨j.val - 1, by omega⟩ (dlFace M (n + 1) ⟨i.val, by omega⟩ f) := by
  funext k
  simp only [dlFace]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> omega)
    | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)

theorem p1b (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (f : Fin (n + 3) → M.Carrier) :
    milnorFace M n i (milnorFace M (n + 1) j f) =
      milnorFace M n ⟨j.val - 1, by omega⟩ (milnorFace M (n + 1) ⟨i.val, by omega⟩ f) := by
  funext k
  simp only [milnorFace]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> omega)


theorem p1c (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    dlFace M n ⟨i.val, by omega⟩ (dlDegen M n i f) = f ∧
    dlFace M n ⟨i.val + 1, by omega⟩ (dlDegen M n i f) = f ∧
    milnorFace M n ⟨i.val, by omega⟩ (milnorDegen M n i f) = f ∧
    milnorFace M n ⟨i.val + 1, by omega⟩ (milnorDegen M n i f) = f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ⟨k, hk⟩ <;> simp only [dlFace, dlDegen, milnorFace, milnorDegen] <;> split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p1d (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h1 h2 : M.Carrier) :
    dlAct M n f M.one = f ∧
    dlAct M n (dlAct M n f h1) h2 = dlAct M n f (M.mul h1 h2) ∧
    milnorAct M n f M.one = f ∧
    milnorAct M n (milnorAct M n f h1) h2 = milnorAct M n f (M.mul h1 h2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ⟨k, hk⟩ <;> simp only [dlAct, milnorAct] <;> (try split_ifs)
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p1e (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) (h : M.Carrier) :
    dlFace M n i (dlAct M (n + 1) f h) = dlAct M n (dlFace M n i f) h ∧
    milnorFace M n i (milnorAct M (n + 1) f h) = milnorAct M n (milnorFace M n i f) h := by
  refine ⟨?_, ?_⟩ <;> funext ⟨k, hk⟩ <;> simp only [dlFace, dlAct, milnorFace, milnorAct] <;> split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p1f (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier) :
    dlDegen M n i (dlAct M n f h) = dlAct M (n + 1) (dlDegen M n i f) h ∧
    milnorDegen M n i (milnorAct M n f h) = milnorAct M (n + 1) (milnorDegen M n i f) h := by
  refine ⟨?_, ?_⟩ <;> funext ⟨k, hk⟩ <;> simp only [dlDegen, dlAct, milnorDegen, milnorAct] <;> split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem aux_congr (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) {d d' : Nat} (h : d = d')
    (hd : d ≤ n) (hd' : d' ≤ n) : suffixProdAux M n f d hd = suffixProdAux M n f d' hd' := by
  subst h; rfl

theorem R1 (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (k : Nat) (hk : k < n + 1)
    (h : k = n) : dlToMilnor M n f ⟨k, hk⟩ = f ⟨k, hk⟩ := by
  subst h
  exact (aux_congr M k f (Nat.sub_self k) _ (Nat.zero_le k)).trans rfl

theorem R2 (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (k : Nat) (hk : k < n + 1)
    (h : k < n) : dlToMilnor M n f ⟨k, hk⟩ =
      M.mul (f ⟨k, hk⟩) (dlToMilnor M n f ⟨k + 1, by omega⟩) := by
  refine (aux_congr M n f (show n - k = (n - (k + 1)) + 1 by omega) _ (by omega)).trans ?_
  rw [suffixProdAux]
  congr 1
  congr 1
  congr 1
  omega

theorem phi_unique (M : MonoidOps) (n : Nat) (f g : Fin (n + 1) → M.Carrier)
    (h0 : g ⟨n, by omega⟩ = f ⟨n, by omega⟩)
    (hs : ∀ k (hk : k < n), g ⟨k, by omega⟩ = M.mul (f ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩)) :
    dlToMilnor M n f = g := by
  have key : ∀ d k (hk : k < n + 1), n - k = d → dlToMilnor M n f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have e : (⟨k, hk⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
      rw [e, R1 M n f n _ rfl, h0]
    | succ d ih =>
      intro k hk hd
      rw [R2 M n f k hk (by omega), hs k (by omega), ih (k + 1) (by omega) (by omega)]
  funext ⟨k, hk⟩
  exact key _ k hk rfl

theorem p2a (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier) :
    dlToMilnor M n (dlAct M n f h) = milnorAct M n (dlToMilnor M n f) h := by
  apply phi_unique
  · simp only [milnorAct, dlAct]
    simp (disch := omega) only [R1]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
  · intro k hk
    simp only [milnorAct, dlAct]
    simp (disch := omega) only [R2]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p2b (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) :
    dlToMilnor M n (dlFace M n i f) = milnorFace M n i (dlToMilnor M (n + 1) f) := by
  apply phi_unique
  · simp only [milnorFace, dlFace]
    split_ifs
    all_goals (try simp (disch := omega) only [R1, R2])
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
  · intro k hk
    simp only [milnorFace, dlFace]
    split_ifs
    all_goals (try simp (disch := omega) only [R1, R2])
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p2c (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    dlToMilnor M (n + 1) (dlDegen M n i f) = milnorDegen M n i (dlToMilnor M n f) := by
  apply phi_unique
  · simp only [milnorDegen, dlDegen]
    split_ifs
    all_goals (try simp (disch := omega) only [R1, R2])
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)
  · intro k hk
    simp only [milnorDegen, dlDegen]
    split_ifs
    all_goals (try simp (disch := omega) only [R1, R2])
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [← M.mul_assoc] <;> congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.mul_one] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [M.one_mul] <;> (try congr 1) <;> (try congr 1) <;> omega)

section grp
variable (G : GroupOps)

theorem cancel1 (a b : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) b = a := by
  rw [G.toMonoid.mul_assoc, G.mul_left_inv, G.toMonoid.mul_one]

theorem cancel1' (a b : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a b) (G.inv b) = a := by
  rw [G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.mul_one]

theorem cancel2 (a b c : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) (G.toMonoid.mul b c) = G.toMonoid.mul a c := by
  rw [← G.toMonoid.mul_assoc, cancel1]

theorem inv_mul_rev (a b : G.toMonoid.Carrier) :
    G.inv (G.toMonoid.mul a b) = G.toMonoid.mul (G.inv b) (G.inv a) := by
  have hw : G.toMonoid.mul (G.toMonoid.mul a b) (G.toMonoid.mul (G.inv b) (G.inv a)) = G.toMonoid.one := by
    rw [G.toMonoid.mul_assoc, ← G.toMonoid.mul_assoc b, G.mul_right_inv, G.toMonoid.one_mul,
      G.mul_right_inv]
  calc G.inv (G.toMonoid.mul a b)
      = G.toMonoid.mul (G.inv (G.toMonoid.mul a b)) G.toMonoid.one := (G.toMonoid.mul_one _).symm
    _ = G.toMonoid.mul (G.toMonoid.mul (G.inv (G.toMonoid.mul a b)) (G.toMonoid.mul a b))
          (G.toMonoid.mul (G.inv b) (G.inv a)) := by rw [G.toMonoid.mul_assoc, hw]
    _ = _ := by rw [G.mul_left_inv, G.toMonoid.one_mul]

theorem cancel_mid (a b h : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a h) (G.inv (G.toMonoid.mul b h)) = G.toMonoid.mul a (G.inv b) := by
  rw [inv_mul_rev, ← G.toMonoid.mul_assoc, cancel1']

theorem p3a (n : Nat) (f : Fin (n + 1) → G.toMonoid.Carrier) :
    milnorToDL G n (dlToMilnor G.toMonoid n f) = f := by
  funext ⟨k, hk⟩
  simp only [milnorToDL]
  split_ifs with h
  · rw [R2 G.toMonoid n f k hk h, cancel1']
  · exact R1 G.toMonoid n f k hk (by omega)

theorem p3b (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) :
    dlToMilnor G.toMonoid n (milnorToDL G n x) = x := by
  apply phi_unique
  · simp only [milnorToDL]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [cancel1] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [cancel2] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [cancel_mid] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
  · intro k hk
    simp only [milnorToDL]
    split_ifs
    rw [cancel1]

theorem p3c (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) (h : G.toMonoid.Carrier) :
    milnorToDL G n (milnorAct G.toMonoid n x h) = dlAct G.toMonoid n (milnorToDL G n x) h := by
  funext ⟨k, hk⟩
  simp only [milnorToDL, milnorAct, dlAct]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [cancel1] <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [cancel2] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [cancel_mid] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p3d (n : Nat) (i : Fin (n + 2)) (x : Fin (n + 2) → G.toMonoid.Carrier) :
    milnorToDL G n (milnorFace G.toMonoid n i x) = dlFace G.toMonoid n i (milnorToDL G (n + 1) x) := by
  funext ⟨k, hk⟩
  simp only [milnorToDL, milnorFace, dlFace]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [cancel1] <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [cancel2] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
    | (rw [cancel_mid] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
theorem p3e (n : Nat) (x y : Fin (n + 1) → G.toMonoid.Carrier) :
    (∃ h : G.toMonoid.Carrier, milnorAct G.toMonoid n x h = y) ↔
    dlBaseProj G.toMonoid n (milnorToDL G n x) = dlBaseProj G.toMonoid n (milnorToDL G n y) := by
  constructor
  · rintro ⟨h, rfl⟩
    funext k
    simp only [dlBaseProj, milnorToDL, milnorAct]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1 <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [cancel1] <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [cancel2] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
      | (rw [cancel_mid] <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> omega)
  · intro hb
    refine ⟨G.toMonoid.mul (G.inv (x ⟨n, by omega⟩)) (y ⟨n, by omega⟩), ?_⟩
    have key : ∀ d k (hk : k < n + 1), n - k = d →
        G.toMonoid.mul (x ⟨k, hk⟩) (G.toMonoid.mul (G.inv (x ⟨n, by omega⟩)) (y ⟨n, by omega⟩)) =
          y ⟨k, hk⟩ := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        have e : (⟨k, hk⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
        rw [e, ← G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.one_mul]
      | succ d ih =>
        intro k hk hd
        have hk' : k < n := by omega
        have hr := congrFun hb ⟨k, hk'⟩
        simp only [dlBaseProj, milnorToDL, hk', dif_pos] at hr
        have ih' := ih (k + 1) (by omega) (by omega)
        rw [← cancel1 G (x ⟨k, hk⟩) (x ⟨k + 1, by omega⟩), G.toMonoid.mul_assoc, ih', hr, cancel1]
    funext ⟨k, hk⟩
    exact key _ k hk rfl

end grp

theorem left_inv_of_surj (M : MonoidOps)
    (hs : ∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) (a : M.Carrier) :
    ∃ b, M.mul b a = M.one := by
  obtain ⟨f, hf⟩ := hs (fun k => if k.val = 0 then M.one else a)
  have h1 := congrFun hf ⟨1, by omega⟩
  have h0 := congrFun hf ⟨0, by omega⟩
  rw [R1 M 1 f 1 (by omega) rfl] at h1
  rw [R2 M 1 f 0 (by omega) (by omega), R1 M 1 f 1 (by omega) rfl, h1] at h0
  exact ⟨f ⟨0, by omega⟩, h0⟩

theorem inv_of_surj (M : MonoidOps)
    (hs : ∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) (a : M.Carrier) :
    ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one := by
  obtain ⟨b, hb⟩ := left_inv_of_surj M hs a
  obtain ⟨c, hc⟩ := left_inv_of_surj M hs b
  have : a = c := by
    calc a = M.mul (M.mul c b) a := by rw [hc, M.one_mul]
      _ = c := by rw [M.mul_assoc, hb, M.mul_one]
  exact ⟨b, hb, by rw [this, hc]⟩

theorem surj_of_inv (M : MonoidOps)
    (hinv : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one)
    (y : Fin 2 → M.Carrier) : ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y := by
  obtain ⟨b, hb1, hb2⟩ := hinv (y ⟨1, by omega⟩)
  refine ⟨fun k => if k.val = 0 then M.mul (y ⟨0, by omega⟩) b else y ⟨1, by omega⟩, ?_⟩
  funext ⟨k, hk⟩
  match k, hk with
  | 0, hk =>
    rw [R2 M 1 _ 0 (by omega) (by omega), R1 M 1 _ 1 (by omega) rfl]
    simp only [if_pos]
    show M.mul (M.mul (y ⟨0, by omega⟩) b) (y ⟨1, by omega⟩) = y ⟨0, hk⟩
    rw [M.mul_assoc, hb1, M.mul_one]
  | 1, hk =>
    rw [R1 M 1 _ 1 (by omega) rfl]
    rfl

noncomputable def toGroup (M : MonoidOps)
    (hinv : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) : GroupOps where
  toMonoid := M
  inv a := Classical.choose (hinv a)
  mul_left_inv a := (Classical.choose_spec (hinv a)).1
  mul_right_inv a := (Classical.choose_spec (hinv a)).2

theorem phi_nat (M : MonoidOps) (f : Fin 2 → M.Carrier) :
    dlToMilnor M 1 f ⟨0, by omega⟩ = M.mul (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) ∧
    dlToMilnor M 1 f ⟨1, by omega⟩ = f ⟨1, by omega⟩ := by
  rw [R2 M 1 f 0 (by omega) (by omega), R1 M 1 f 1 (by omega) rfl]
  exact ⟨rfl, rfl⟩

end OMA.P_mo_450443

open OMA.P_mo_450443 in
/-- Index bookkeeping for the bar and join simplicial maps; the comparison map is characterized by its suffix recursion, inverted by consecutive ratios for groups; a monoid with surjective stage-1 comparison has left inverses hence is a group; concrete Nat witnesses are computed. -/
theorem OMA.solution : type_of% @OMA.S_mo_450443.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun M n i j hij f => ⟨p1a M n i j hij f, p1b M n i j hij f⟩, p1c, p1d, p1e, p1f⟩
  · exact ⟨p2a, p2b, p2c, fun M f => phi_nat M f⟩
  · exact ⟨p3a, p3b, p3c, p3d, p3e⟩
  · refine ⟨fun M => ⟨⟨fun hs => inv_of_surj M hs, fun hinv => surj_of_inv M hinv⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hinv n
      let G := toGroup M hinv
      refine ⟨fun f g hfg => ?_, fun y => ⟨milnorToDL G n y, p3b G n y⟩⟩
      rw [← p3a G n f, ← p3a G n g]
      exact congrArg (milnorToDL G n) hfg
    · intro h
      exact inv_of_surj M (h 1).2
    · intro f g hfg
      have h0 := congrFun hfg ⟨0, by omega⟩
      have h1 := congrFun hfg ⟨1, by omega⟩
      rw [(phi_nat natAddMonoid f).1, (phi_nat natAddMonoid g).1] at h0
      rw [(phi_nat natAddMonoid f).2, (phi_nat natAddMonoid g).2] at h1
      change f ⟨0, _⟩ + f ⟨1, _⟩ = g ⟨0, _⟩ + g ⟨1, _⟩ at h0
      have e0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩ := by
        rw [h1] at h0; exact Nat.add_right_cancel h0
      funext ⟨k, hk⟩
      rcases k with _ | _ | k
      · exact e0
      · exact h1
      · omega
    · refine ⟨fun k => if k.val = 0 then 0 else 1, fun f hf => ?_⟩
      have h0 := congrFun hf ⟨0, by omega⟩
      have h1 := congrFun hf ⟨1, by omega⟩
      rw [(phi_nat natAddMonoid f).1] at h0
      rw [(phi_nat natAddMonoid f).2] at h1
      change f ⟨0, _⟩ + f ⟨1, _⟩ = 0 at h0
      change f ⟨1, _⟩ = 1 at h1
      omega
    · refine ⟨fun _ => 0, fun k => if k.val = 0 then 1 else 0, fun h => ?_, ?_⟩
      · have := congrFun h ⟨0, by omega⟩
        exact absurd this (by decide)
      · funext ⟨k, hk⟩
        match k, hk with
        | 0, _ => rfl
        | 1, _ => rfl
    · refine ⟨fun k => if k.val = 0 then 1 else 0, fun f hf => ?_⟩
      have h0 := congrFun hf ⟨0, by omega⟩
      have h1 := congrFun hf ⟨1, by omega⟩
      rw [(phi_nat natMulMonoid f).1] at h0
      rw [(phi_nat natMulMonoid f).2] at h1
      change f ⟨0, _⟩ * f ⟨1, _⟩ = 1 at h0
      change f ⟨1, _⟩ = 0 at h1
      rw [h1, Nat.mul_zero] at h0
      exact absurd h0 (by decide)
