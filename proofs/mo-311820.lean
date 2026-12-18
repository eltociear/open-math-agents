import OMAStatements.S_mo_311820
import Mathlib

namespace OMA.P_mo_311820
open OMA.S_mo_311820

variable {K : Type} (F : FieldData K)

theorem add_zero' (a : K) : F.add a F.zero = a := by rw [F.add_comm]; exact F.zero_add a

theorem mul_one' (a : K) : F.mul a F.one = a := by rw [F.mul_comm]; exact F.one_mul a

theorem right_distrib' (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem idem_zero (x : K) (h : F.add x x = x) : x = F.zero := by
  have := congrArg (fun y => F.add y (F.neg x)) h
  simp only [F.add_assoc, F.add_neg, add_zero'] at this
  exact this

theorem mul_zero' (a : K) : F.mul a F.zero = F.zero := by
  apply idem_zero F
  rw [← F.left_distrib, F.zero_add]

theorem zero_mul' (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact mul_zero' F a

/-- Field structure on `K` induced by the data (inverse of zero normalized to zero). -/
noncomputable def toField : Field K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  inv := fun a => by classical exact if a = F.zero then F.zero else F.inv a
  npow := fun n x => fPow F x n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  sub := fun a b => F.add a (F.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := @nsmulRec K ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec K ⟨F.zero⟩ ⟨F.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := add_zero' F
  add_comm := F.add_comm
  neg_add_cancel := fun a => by
    show F.add (F.neg a) a = F.zero
    rw [F.add_comm]; exact F.add_neg a
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := mul_one' F
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := right_distrib' F
  zero_mul := zero_mul' F
  mul_zero := mul_zero' F
  exists_pair_ne := ⟨F.one, F.zero, F.one_ne_zero⟩
  mul_inv_cancel := fun a ha => by
    classical
    show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
    rw [if_neg (show ¬ a = F.zero from ha)]; exact F.mul_inv_cancel a ha
  inv_zero := by classical exact if_pos rfl
  nnqsmul := _
  qsmul := _

theorem tele (q : K) (n : ℕ) :
    F.mul (fSub F (fPow F q 2) F.one) (qIntScaled F q n) = fSub F (fPow F q (2 * n)) F.one := by
  letI := toField F
  change (q ^ 2 - 1) * qIntScaled F q n = q ^ (2 * n) - 1
  induction n with
  | zero => change (q ^ 2 - 1) * 0 = q ^ 0 - 1; simp
  | succ n ih =>
    change (q ^ 2 - 1) * (qIntScaled F q n + q ^ (2 * n)) = q ^ (2 * (n + 1)) - 1
    rw [mul_add, ih]; ring

theorem scaled_ne (q : K) (n : ℕ) (hq : fPow F q (2 * (n + 1)) ≠ F.one) :
    qIntScaled F q (n + 1) ≠ F.zero := by
  letI := toField F
  intro h
  have := tele F q (n + 1)
  change (q ^ 2 - 1) * qIntScaled F q (n + 1) = q ^ (2 * (n + 1)) - 1 at this
  change qIntScaled F q (n + 1) = 0 at h
  change q ^ (2 * (n + 1)) ≠ 1 at hq
  rw [h, mul_zero] at this
  exact hq (sub_eq_zero.mp this.symm)

theorem inv_eq (q : K) (hq : q ≠ F.zero) : F.inv q = (toField F).inv q := by
  classical
  show F.inv q = if q = F.zero then F.zero else F.inv q
  rw [if_neg hq]

theorem sum_eq (d : ℕ) (g : Fin d → K) : fSumFin F g = (letI := toField F; ∑ i, g i) := by
  letI := toField F
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

end OMA.P_mo_311820

open OMA.S_mo_311820 OMA.P_mo_311820 in
/-- Turn the field data into a Mathlib field: telescoping by induction, nonvanishing from
q^(2n) ≠ 1, the basis sums are Kronecker sums, and an endomorphism fixes 1 + 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_311820.main := by
  refine ⟨⟨fun F q n => tele F q n, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K F q ⟨hq0, hq⟩
    letI := toField F
    have hinv : F.inv q ≠ F.zero := by
      rw [inv_eq F q hq0]; exact inv_ne_zero (show q ≠ 0 from hq0)
    have hInt : ∀ n, 1 ≤ n → qInt F q n ≠ F.zero := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 := scaled_ne F q k (hq _ (by omega))
      change (F.inv q) ^ k * qIntScaled F q (k + 1) ≠ 0
      exact mul_ne_zero (pow_ne_zero _ (show F.inv q ≠ 0 from hinv)) h1
    refine ⟨hInt, fun n => ?_⟩
    induction n with
    | zero => exact F.one_ne_zero
    | succ n ih =>
      change qFact F q n * qInt F q (n + 1) ≠ 0
      exact mul_ne_zero ih (hInt _ (by omega))
  · intro K F q m hm hq0 hqm hq2
    letI := toField F
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := tele F q (k + 1)
    change (q ^ 2 - 1) * qIntScaled F q (k + 1) = q ^ (2 * (k + 1)) - 1 at this
    change q ^ (k + 1) = 1 at hqm
    change q ^ 2 ≠ 1 at hq2
    rw [mul_comm 2, pow_mul, hqm, one_pow, sub_self] at this
    have hS : qIntScaled F q (k + 1) = 0 :=
      (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hq2)
    change (F.inv q) ^ k * qIntScaled F q (k + 1) = 0
    rw [hS, mul_zero]
  · intro K F d c
    letI := toField F
    have hb : basisLinComb F c = c := by
      funext i
      simp only [basisLinComb, sum_eq, stdBasisVec]
      change ∑ j, c j * (if i.val = j.val then (1 : K) else 0) = c i
      simp [Fin.val_inj, eq_comm]
    refine ⟨hb, fun h j => ?_⟩
    rw [hb] at h
    exact congrFun h j
  · intro K F two h2 h22 σ hσ
    have hs : σ.fn two = two := by
      show σ.fn (F.add F.one F.one) = F.add F.one F.one
      rw [σ.map_add, σ.map_one]
    rw [hs] at hσ
    apply h22
    have := F.mul_inv_cancel two h2
    rw [← hσ] at this
    exact this
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [twoIntPow]
    omega
