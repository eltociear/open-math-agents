import OMAStatements.S_mo_127351
import Mathlib

namespace OMA.P_mo_127351
open OMA.S_mo_127351

instance zW (W : WittRing) : Zero W.R := ⟨W.zero⟩
instance aW (W : WittRing) : Add W.R := ⟨W.add⟩
instance nW (W : WittRing) : Neg W.R := ⟨W.neg⟩

instance grpW (W : WittRing) : AddCommGroup W.R where
  add_assoc := W.add_assoc
  zero_add := W.zero_add
  add_zero x := by show W.add x W.zero = x; rw [W.add_comm]; exact W.zero_add x
  add_comm := W.add_comm
  neg_add_cancel x := by show W.add (W.neg x) x = W.zero; rw [W.add_comm]; exact W.add_neg x
  nsmul := nsmulRec
  zsmul := zsmulRec

instance zD {W : WittRing} {p : Nat} (D : DieudonneMod W p) : Zero D.M := ⟨D.zero⟩
instance aD {W : WittRing} {p : Nat} (D : DieudonneMod W p) : Add D.M := ⟨D.add⟩
instance nD {W : WittRing} {p : Nat} (D : DieudonneMod W p) : Neg D.M := ⟨D.neg⟩

instance grpD {W : WittRing} {p : Nat} (D : DieudonneMod W p) : AddCommGroup D.M where
  add_assoc := D.add_assoc
  zero_add := D.zero_add
  add_zero x := by show D.add x D.zero = x; rw [D.add_comm]; exact D.zero_add x
  add_comm := D.add_comm
  neg_add_cancel x := by show D.add (D.neg x) x = D.zero; rw [D.add_comm]; exact D.add_neg x
  nsmul := nsmulRec
  zsmul := zsmulRec

section
variable {W : WittRing} {p : Nat} (D : DieudonneMod W p)

lemma addE (x y : D.M) : D.add x y = x + y := rfl
lemma zeroE : D.zero = (0 : D.M) := rfl
lemma negE (x : D.M) : D.neg x = -x := rfl

def smulH (a : W.R) : D.M →+ D.M := AddMonoidHom.mk' (D.smul a) (D.smul_add a)
def FH : D.M →+ D.M := AddMonoidHom.mk' D.F D.F_add
def VH : D.M →+ D.M := AddMonoidHom.mk' D.V D.V_add

lemma smul_sub' (a : W.R) (x y : D.M) : D.smul a (x - y) = D.smul a x - D.smul a y :=
  (smulH D a).map_sub x y
lemma smul_add'' (a : W.R) (x y : D.M) : D.smul a (x + y) = D.smul a x + D.smul a y :=
  D.smul_add a x y
lemma smul_neg'' (a : W.R) (x : D.M) : D.smul a (-x) = -(D.smul a x) := (smulH D a).map_neg x
lemma smul_zero' (a : W.R) : D.smul a 0 = 0 := (smulH D a).map_zero

lemma tf_cancel (h : IsPTorsionFree D) (x y : D.M)
    (hxy : D.smul (W.ofNat p) x = D.smul (W.ofNat p) y) : x = y := by
  have := h (x - y) (by rw [zeroE, smul_sub', hxy, sub_self])
  exact sub_eq_zero.mp this

lemma F_inj (h : IsPTorsionFree D) (x y : D.M) (hxy : D.F x = D.F y) : x = y := by
  apply tf_cancel D h; rw [← D.VF, ← D.VF, hxy]

lemma V_inj (h : IsPTorsionFree D) (x y : D.M) (hxy : D.V x = D.V y) : x = y := by
  apply tf_cancel D h; rw [← D.FV, ← D.FV, hxy]
end

def frobH (W : WittRing) : W.R →+ W.R := AddMonoidHom.mk' W.frob W.frob_add

lemma frob_ofNat (W : WittRing) (n : Nat) : W.frob (W.ofNat n) = W.ofNat n := by
  induction n with
  | zero => exact (frobH W).map_zero
  | succ n ih => show W.frob (W.add (W.ofNat n) W.one) = W.add (W.ofNat n) W.one
                 rw [W.frob_add, ih, W.frob_one]

lemma frob_pow (W : WittRing) (a : W.R) (n : Nat) : W.frob (W.pow a n) = W.pow (W.frob a) n := by
  induction n with
  | zero => exact W.frob_one
  | succ n ih => show W.frob (W.mul (W.pow a n) a) = W.mul (W.pow (W.frob a) n) (W.frob a)
                 rw [W.frob_mul, ih]

lemma frob_P (W : WittRing) (p n : Nat) : W.frob (W.pow (W.ofNat p) n) = W.pow (W.ofNat p) n := by
  rw [frob_pow, frob_ofNat]

lemma frobInv_P (W : WittRing) (p n : Nat) :
    W.frobInv (W.pow (W.ofNat p) n) = W.pow (W.ofNat p) n := by
  conv_lhs => rw [← frob_P W p n]
  exact W.frob_inv_left _

lemma frobInv_add (W : WittRing) (a b : W.R) :
    W.frobInv (W.add a b) = W.add (W.frobInv a) (W.frobInv b) := by
  conv_lhs => rw [← W.frob_inv_right a, ← W.frob_inv_right b, ← W.frob_add]
  exact W.frob_inv_left _

lemma frobInv_mul (W : WittRing) (a b : W.R) :
    W.frobInv (W.mul a b) = W.mul (W.frobInv a) (W.frobInv b) := by
  conv_lhs => rw [← W.frob_inv_right a, ← W.frob_inv_right b, ← W.frob_mul]
  exact W.frob_inv_left _

lemma pow1 (W : WittRing) (a : W.R) : W.pow a 1 = a := W.one_mul a

lemma pow_succ' (W : WittRing) (a : W.R) (n : Nat) : W.pow a (n + 1) = W.mul (W.pow a n) a := rfl

lemma iter_succ' {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterEnd f (n + 1) x = iterEnd f n (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show f (iterEnd f (n + 1) x) = f (iterEnd f n (f x)); rw [ih]

end OMA.P_mo_127351

open OMA.S_mo_127351 OMA.P_mo_127351 in
/-- Abelian-group bookkeeping: F,V injective via VF = FV = p and p-torsion-freeness;
p-adic lifting by induction on n and successive approximation with the completeness
witness; duality via σ∘σ⁻¹ = id; explicit integer checks for the rank-2 examples. -/
theorem OMA.solution : type_of% @OMA.S_mo_127351.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W p D htf
    refine ⟨F_inj D htf, V_inj D htf, fun n => ?_, fun x => ⟨?_, ?_⟩⟩
    · induction n with
      | zero => intro x; exact ⟨(D.one_smul x).symm, (D.one_smul x).symm⟩
      | succ n ih =>
        intro x
        constructor
        · show D.F (iterEnd D.F n (iterEnd D.V (n + 1) x)) = _
          rw [iter_succ', (ih (D.V x)).1, D.F_smul, frob_P, D.FV, pow_succ', D.mul_smul]
        · show D.V (iterEnd D.V n (iterEnd D.F (n + 1) x)) = _
          rw [iter_succ', (ih (D.F x)).2, D.V_smul, frobInv_P, D.VF, pow_succ', D.mul_smul]
    · constructor
      · rintro ⟨z, hz⟩
        rw [pow1, ← D.FV] at hz
        exact ⟨z, F_inj D htf _ _ hz⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [pow1, D.FV]⟩
    · constructor
      · rintro ⟨z, hz⟩
        rw [pow1, ← D.VF] at hz
        exact ⟨z, V_inj D htf _ _ hz⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [pow1, D.VF]⟩
  · intro W p D1 D2 Φ htf
    have ΦH : D1.M →+ D2.M := AddMonoidHom.mk' Φ.toFun Φ.map_add
    have Φsub : ∀ x y, Φ.toFun (x - y) = Φ.toFun x - Φ.toFun y :=
      (AddMonoidHom.mk' Φ.toFun Φ.map_add).map_sub
    have Φadd' : ∀ x y, Φ.toFun (x + y) = Φ.toFun x + Φ.toFun y := Φ.map_add
    have Φneg : ∀ x, Φ.toFun (-x) = -Φ.toFun x :=
      (AddMonoidHom.mk' Φ.toFun Φ.map_add).map_neg
    have Φzero : Φ.toFun 0 = 0 := (AddMonoidHom.mk' Φ.toFun Φ.map_add).map_zero
    refine ⟨⟨fun h x => ?_, fun h x => ?_⟩, fun hsep hmod => ?_, fun hc hs hsurj => ?_⟩
    · apply F_inj D2 htf
      rw [← h, D1.FV, Φ.map_smul, D2.FV]
    · apply V_inj D2 htf
      rw [← h, D1.VF, Φ.map_smul, D2.VF]
    · have hn : ∀ (n : Nat) (x : D1.M), DivByPow D2 n (Φ.toFun x) → DivByPow D1 n x := by
        intro n
        induction n with
        | zero => intro x _; exact ⟨x, (D1.one_smul x).symm⟩
        | succ n ih =>
          rintro x ⟨z, hz⟩
          rw [pow_succ', W.mul_comm, D2.mul_smul] at hz
          obtain ⟨x1, hx1⟩ := hmod x ⟨D2.smul (W.pow (W.ofNat p) n) z, by rw [pow1, hz]⟩
          rw [pow1] at hx1
          rw [hx1, Φ.map_smul] at hz
          obtain ⟨y, hy⟩ := ih x1 ⟨z, tf_cancel D2 htf _ _ hz⟩
          refine ⟨y, ?_⟩
          rw [hx1, hy, pow_succ', W.mul_comm, D1.mul_smul]
      refine ⟨hn, fun x y hxy => ?_⟩
      have h0 : x - y = D1.zero := by
        apply hsep
        intro n
        apply hn
        refine ⟨0, ?_⟩
        rw [Φsub, hxy, sub_self]
        exact (smul_zero' D2 _).symm
      exact sub_eq_zero.mp h0
    · intro y
      choose g hg using hsurj
      choose h hh using hg
      let Y : Nat → D2.M := fun n => Nat.rec y (fun _ t => h t) n
      let c : Nat → D1.M := fun n => g (Y n)
      obtain ⟨s, hs'⟩ := hc c
      have claim : ∀ n, y - Φ.toFun (pPartialSum D1 c n) =
          D2.smul (W.pow (W.ofNat p) n) (Y n) := by
        intro n
        induction n with
        | zero =>
          show y - Φ.toFun 0 = D2.smul W.one y
          rw [Φzero, D2.one_smul, sub_zero]
        | succ n ih =>
          show y - Φ.toFun (D1.add (pPartialSum D1 c n)
              (D1.smul (W.pow (W.ofNat p) n) (c n))) = _
          rw [Φ.map_add, Φ.map_smul, addE]
          have e := hh (Y n)
          rw [pow1, addE, negE] at e
          have hY : Y (n + 1) = h (Y n) := rfl
          rw [hY, pow_succ', D2.mul_smul, ← e, smul_add'' D2, smul_neg'' D2, ← ih]
          have hc' : c n = g (Y n) := rfl
          rw [hc']
          abel
      refine ⟨s, ?_⟩
      have h0 : y - Φ.toFun s = D2.zero := by
        apply hs
        intro n
        obtain ⟨t, ht⟩ := hs' n
        refine ⟨Y n - Φ.toFun t, ?_⟩
        rw [addE, negE] at ht
        have := congrArg Φ.toFun ht
        rw [Φ.map_smul, Φadd', Φneg] at this
        rw [smul_sub' D2, ← claim n, ← this]
        abel
      exact (sub_eq_zero.mp h0).symm
  · intro W p D φ
    refine ⟨fun x y => ?_, fun a x => ?_, fun x y => ?_, fun a x => ?_, fun x => ⟨?_, ?_⟩⟩
    · simp only [dualF, D.V_add, φ.map_add, W.frob_add]
    · simp only [dualF, D.V_smul, φ.map_smul, W.frob_mul, W.frob_inv_right]
    · simp only [dualV, D.F_add, φ.map_add, frobInv_add]
    · simp only [dualV, D.F_smul, φ.map_smul, frobInv_mul, W.frob_inv_left]
    · rw [W.frob_inv_right, D.FV, φ.map_smul]
    · rw [W.frob_inv_left, D.VF, φ.map_smul]
  · intro p _ v
    refine ⟨by simp [ordF, ordV], by simp [ordF, ordV], ?_, by simp [ssF, ssV],
      by simp [ssF], ?_⟩
    · simp only [ordF]
      constructor
      · rintro ⟨⟨h1, _⟩, w, _, h4⟩
        refine ⟨h1, ?_⟩
        have := dvd_add h4 (dvd_mul_right p w.2)
        simpa using this
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, dvd_mul_right _ _⟩, (v.1, 0), by simp, by simpa using h2⟩
    · simp only [ssF]
      constructor
      · rintro ⟨_, h2⟩
        exact ⟨(v.2, 0), by simpa using h2, by simp⟩
      · rintro ⟨w, h3, _⟩
        refine ⟨dvd_mul_right _ _, ?_⟩
        have := dvd_add h3 (dvd_mul_right p w.2)
        simpa using this
