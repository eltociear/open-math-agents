import OMAStatements.S_mo_417725
import Mathlib

namespace OMA.P_mo_417725
open OMA.S_mo_417725

/-- The field structure carried by the data (inverse totalised at zero). -/
noncomputable instance instField (F : OrderedFieldData) : Field F.K :=
  letI : Add F.K := ⟨F.add⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  letI : Inv F.K := ⟨fun a => @ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)⟩
  Field.ofMinimalAxioms F.K F.add_assoc F.zero_add
    (fun a => (F.add_comm _ _).trans (F.add_neg_cancel a))
    F.mul_assoc F.mul_comm F.one_mul
    (fun a ha => by
      show F.mul a (@ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)) = F.one
      rw [if_neg (show ¬ a = F.zero from ha)]
      exact F.mul_inv_cancel a ha)
    (by
      show (@ite _ (F.zero = F.zero) (Classical.propDecidable _) F.zero (F.inv F.zero)) = F.zero
      rw [if_pos rfl])
    F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

@[simp] theorem ea (F : OrderedFieldData) (a b : F.K) : F.add a b = a + b := rfl
@[simp] theorem em (F : OrderedFieldData) (a b : F.K) : F.mul a b = a * b := rfl
@[simp] theorem en (F : OrderedFieldData) (a : F.K) : F.neg a = -a := rfl
@[simp] theorem ez (F : OrderedFieldData) : F.zero = 0 := rfl
@[simp] theorem eo (F : OrderedFieldData) : F.one = 1 := rfl
@[simp] theorem es (F : OrderedFieldData) (a b : F.K) : sub F a b = a - b := rfl

theorem zero_lt_one' (F : OrderedFieldData) : F.lt (0 : F.K) 1 := by
  rcases F.lt_total (0 : F.K) 1 with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · exfalso
    have h1 : F.lt ((-1 : F.K) + 1) (-1 + 0) := F.add_lt_add_left _ _ _ h
    rw [neg_add_cancel, add_zero] at h1
    have h2 : F.lt (0 : F.K) ((-1) * (-1)) := F.mul_pos _ _ h1 h1
    rw [neg_mul_neg, one_mul] at h2
    exact F.lt_irrefl _ (F.lt_trans _ _ _ h2 h)

noncomputable instance instLO (F : OrderedFieldData) : LinearOrder F.K where
  le a b := F.lt a b ∨ a = b
  lt := F.lt
  le_refl a := Or.inr rfl
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (F.lt_trans _ _ _ h1 h2)
      · exact Or.inl h1
    · exact h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h2 | rfl)
      · exact F.lt_irrefl _ (F.lt_trans _ _ _ h h2)
      · exact F.lt_irrefl _ h
    · rintro ⟨h1 | rfl, h2⟩
      · exact h1
      · exact absurd (Or.inr rfl) h2
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact absurd (F.lt_trans _ _ _ h1 h2) (F.lt_irrefl _)
      · rfl
    · rfl
  le_total a b := by
    rcases F.lt_total a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

instance instOAM (F : OrderedFieldData) : IsOrderedAddMonoid F.K where
  add_le_add_left a b h c := by
    rcases h with h | rfl
    · refine Or.inl ?_
      have h2 : F.lt (c + a) (c + b) := F.add_lt_add_left a b c h
      rwa [add_comm c a, add_comm c b] at h2
    · exact Or.inr rfl

instance instZLO (F : OrderedFieldData) : ZeroLEOneClass F.K := ⟨Or.inl (zero_lt_one' F)⟩

instance instSOR (F : OrderedFieldData) : IsStrictOrderedRing F.K :=
  IsStrictOrderedRing.of_mul_pos (fun a b ha hb => F.mul_pos a b ha hb)

@[simp] theorem ofNat_eq (F : OrderedFieldData) (n : ℕ) : ofNat F n = (n : F.K) := by
  induction n with
  | zero => simp [ofNat]
  | succ k ih => simp [ofNat, ih]

@[simp] theorem ofInt_eq (F : OrderedFieldData) (z : ℤ) : ofInt F z = (z : F.K) := by
  cases z with
  | ofNat n => simp [ofInt]
  | negSucc n => simp [ofInt, Int.cast_negSucc]

@[simp] theorem pow_eq (F : OrderedFieldData) (a : F.K) (n : ℕ) : pow F a n = a ^ n := by
  induction n with
  | zero => simp [pow]
  | succ k ih => simp [pow, ih, pow_succ]

theorem vext {K : Type} {a b : Vec3 K} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by
  cases a; cases b; simp_all

theorem solv_eta (F : OrderedFieldData) (α : F.K) (v : Vec3 F.K) :
    solvAd F α v = ![![0, 0, 0], ![-v.c1, v.c0, 0], ![-(α * v.c2), 0, α * v.c0]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem heis_eta (F : OrderedFieldData) (v : Vec3 F.K) :
    heisAd F v = ![![0, 0, 0], ![0, 0, 0], ![-v.c1, v.c0, 0]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem id_eta (F : OrderedFieldData) :
    mat3Id F = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem diag_eta (F : OrderedFieldData) (a b c : F.K) :
    mat3Diag F a b c = ![![a, 0, 0], ![0, b, 0], ![0, 0, c]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem aff_eta (F : OrderedFieldData) (a b u v : F.K) :
    affineMat3 F a b u v = ![![a, 0, u], ![0, b, v], ![0, 0, 1]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Part 1 -/

theorem part1 (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
      (∀ u, solvBracket F α u u = vec3Zero F) ∧
      (∀ u v w,
        vec3Add F (vec3Add F (solvBracket F α u (solvBracket F α v w))
                             (solvBracket F α v (solvBracket F α w u)))
                  (solvBracket F α w (solvBracket F α u v)) = vec3Zero F) ∧
      (∀ u1 v1 u2 v2, solvBracket F α (solvBracket F α u1 v1) (solvBracket F α u2 v2) = vec3Zero F) ∧
      (∀ v, (∀ w, solvBracket F α v w = vec3Zero F) ↔ v = vec3Zero F) ∧
      (∀ u v, solvAd F α u = solvAd F α v → u = v) ∧
      (∀ n : Nat, iterAdH F α n ⟨F.zero, F.one, F.zero⟩ ≠ vec3Zero F) := by
  have hα' : α ≠ (0 : F.K) := hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    apply vext <;> simp [solvBracket, vec3Zero]
  · intro u v w
    apply vext <;> simp [solvBracket, vec3Zero, vec3Add] <;> ring
  · intro u1 v1 u2 v2
    apply vext <;> simp [solvBracket, vec3Zero]
  · intro v
    constructor
    · intro h
      have h1 := h ⟨F.one, F.zero, F.zero⟩
      have h2 := h ⟨F.zero, F.one, F.zero⟩
      have a1 := congrArg Vec3.c1 h1
      have a2 := congrArg Vec3.c2 h1
      have b1 := congrArg Vec3.c1 h2
      simp only [solvBracket, vec3Zero, es, em, ez, eo] at a1 a2 b1
      apply vext
      · show v.c0 = (0 : F.K)
        linear_combination b1
      · show v.c1 = (0 : F.K)
        linear_combination -a1
      · show v.c2 = (0 : F.K)
        rcases mul_eq_zero.mp a2 with h | h
        · exact absurd h hα'
        · linear_combination -h
    · rintro rfl w
      apply vext <;> simp [solvBracket, vec3Zero]
  · intro u v h
    have h10 : -u.c1 = -v.c1 := congrFun (congrFun h 1) 0
    have h11 : u.c0 = v.c0 := congrFun (congrFun h 1) 1
    have h20 : -(α * u.c2) = -(α * v.c2) := congrFun (congrFun h 2) 0
    exact vext h11 (neg_inj.mp h10) (mul_left_cancel₀ hα' (neg_inj.mp h20))
  · intro n
    have key : iterAdH F α n ⟨F.zero, F.one, F.zero⟩ = ⟨F.zero, F.one, F.zero⟩ := by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [iterAdH, ih]
        apply vext <;> simp [solvBracket]
    intro hn
    rw [key] at hn
    exact F.zero_ne_one (congrArg Vec3.c1 hn).symm

/-! ### Part 2 -/

theorem ad_diag_iff (F : OrderedFieldData) (α : F.K) (_hα : α ≠ (0 : F.K)) (d0 d1 d2 : F.K) :
    (∃ v : Vec3 F.K, solvAd F α v = mat3Diag F d0 d1 d2) ↔ d0 = 0 ∧ d2 = α * d1 := by
  constructor
  · rintro ⟨v, h⟩
    have h00 : (0 : F.K) = d0 := congrFun (congrFun h 0) 0
    have h11 : v.c0 = d1 := congrFun (congrFun h 1) 1
    have h22 : α * v.c0 = d2 := congrFun (congrFun h 2) 2
    exact ⟨h00.symm, by rw [← h22, h11]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨d1, 0, 0⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [solv_eta, diag_eta]

theorem replica_d0 (F : OrderedFieldData) (α d0 d1 d2 : F.K) (h : IsDiagReplica F α d0 d1 d2) :
    d0 = 0 := by
  have h1 := h 1 0 0 (by simp)
  simpa using h1

theorem rat_closed (F : OrderedFieldData) (α : F.K) (hα : α ≠ (0 : F.K)) :
    IsRational F α → ReplicaClosed F α := by
  rintro ⟨p, q, hq, hpq⟩ d0 d1 d2 h
  simp only [em, ofInt_eq] at hpq
  rw [ad_diag_iff F α hα]
  refine ⟨replica_d0 F α d0 d1 d2 h, ?_⟩
  have h1 := h 0 p (-q) (by
    simp only [ea, em, ez, eo, ofInt_eq]
    push_cast
    linear_combination -hpq)
  simp only [ea, em, ez, ofInt_eq] at h1
  push_cast at h1
  have hq' : (q : F.K) ≠ 0 := Int.cast_ne_zero.mpr hq
  apply mul_left_cancel₀ hq'
  linear_combination -h1 - d1 * hpq

theorem irr_replica (F : OrderedFieldData) (α : F.K) (hirr : ¬ IsRational F α) :
    IsDiagReplica F α F.zero F.one F.zero := by
  intro c0 c1 c2 hrel
  simp only [ea, em, ez, eo, ofInt_eq] at hrel ⊢
  by_cases hc2 : c2 = 0
  · subst hc2
    simp only [Int.cast_zero] at hrel ⊢
    linear_combination hrel
  · exact absurd (show IsRational F α from ⟨-c1, c2, hc2, by
      simp only [em, ofInt_eq]
      push_cast
      linear_combination hrel⟩) hirr

theorem closed_rat (F : OrderedFieldData) (α : F.K) (hα : α ≠ (0 : F.K)) :
    ReplicaClosed F α → IsRational F α := by
  intro hc
  by_contra hirr
  have h := (ad_diag_iff F α hα _ _ _).mp (hc _ _ _ (irr_replica F α hirr))
  have h2 := h.2
  simp only [ez, eo] at h2
  exact hα (by linear_combination -h2)

theorem deriv (F : OrderedFieldData) (α : F.K) :
    IsSolvDerivation F α (mat3Diag F F.zero F.one F.zero) := by
  intro u v
  apply vext <;> simp [mat3Act, solvBracket, vec3Add, diag_eta] <;> ring

theorem not_ad (F : OrderedFieldData) (α : F.K) (hα : α ≠ (0 : F.K)) (v : Vec3 F.K) :
    solvAd F α v ≠ mat3Diag F F.zero F.one F.zero := by
  intro h
  have h' := (ad_diag_iff F α hα _ _ _).mp ⟨v, h⟩
  have h2 := h'.2
  simp only [ez, eo] at h2
  exact hα (by linear_combination -h2)

theorem part2 (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
      (ReplicaClosed F α ↔ IsRational F α) ∧
      (¬ IsRational F α →
        let D := mat3Diag F F.zero F.one F.zero
        IsDiagReplica F α F.zero F.one F.zero ∧
        IsSolvDerivation F α D ∧
        (∀ v : Vec3 F.K, solvAd F α v ≠ D)) := by
  refine ⟨⟨closed_rat F α hα, rat_closed F α hα⟩, ?_⟩
  intro hirr D
  exact ⟨irr_replica F α hirr, deriv F α, not_ad F α hα⟩

/-! ### Part 3 -/

noncomputable def realData : OrderedFieldData where
  K := ℝ
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a⁻¹
  lt := fun a b => a < b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  lt_total := lt_trichotomy
  add_lt_add_left := fun _ _ c h => (add_lt_add_iff_left c).mpr h
  mul_pos := fun _ _ => mul_pos

theorem rnat (n : ℕ) : (ofNat realData n : ℝ) = (n : ℝ) := by
  induction n with
  | zero => exact (Nat.cast_zero (R := ℝ)).symm
  | succ k ih => exact (congrArg (fun x : ℝ => x + (1 : ℝ)) ih).trans (Nat.cast_succ (R := ℝ) k).symm

theorem rint (z : ℤ) : (ofInt realData z : ℝ) = (z : ℝ) := by
  cases z with
  | ofNat n => exact (rnat n).trans (Int.cast_natCast (R := ℝ) n).symm
  | negSucc n =>
    exact (congrArg (fun x : ℝ => -x) (rnat (n + 1))).trans (Int.cast_negSucc (R := ℝ) n).symm

theorem sqrt2_irr : ¬ IsRational realData (Real.sqrt 2) := by
  rintro ⟨p, q, hq, h⟩
  have h' : (q : ℝ) * Real.sqrt 2 = (p : ℝ) := by
    rw [← rint q, ← rint p]
    exact h
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  apply irrational_sqrt_two
  refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hq', mul_comm]
  exact h'.symm

theorem part3 : ∃ (F : OrderedFieldData) (α : F.K),
      F.mul α α = F.add F.one F.one ∧
      α ≠ F.zero ∧
      ¬ IsRational F α ∧
      ¬ ReplicaClosed F α := by
  have hne : Real.sqrt 2 ≠ (0 : ℝ) := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨realData, Real.sqrt 2, ?_, hne, sqrt2_irr, ?_⟩
  · show Real.sqrt 2 * Real.sqrt 2 = (1 : ℝ) + 1
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  · intro hc
    exact sqrt2_irr ((part2 realData (Real.sqrt 2) hne).1.mp hc)

/-! ### Part 4 -/

theorem dual_pow (F : OrderedFieldData) (a' : F.K) (n : ℕ) :
    dualPow F ⟨F.one, a'⟩ n = ⟨F.one, F.mul (ofNat F n) a'⟩ := by
  induction n with
  | zero => simp [dualPow]
  | succ k ih =>
    rw [dualPow, ih]
    simp only [dualMul, Dual.mk.injEq, ea, em, eo, ofNat_eq]
    push_cast
    refine ⟨by ring, by ring⟩

theorem part4 (F : OrderedFieldData) (p q : Nat) :
      InGpq F p q (mat3Id F) ∧
      (∀ A B, InGpq F p q A → InGpq F p q B → InGpq F p q (mat3Mul F A B)) ∧
      (∀ A, InGpq F p q A → ∃ B, InGpq F p q B ∧ mat3Mul F A B = mat3Id F ∧ mat3Mul F B A = mat3Id F) ∧
      (∀ a' b' : F.K,
        dualPow F ⟨F.one, a'⟩ p = dualPow F ⟨F.one, b'⟩ q ↔
        F.mul (ofNat F p) a' = F.mul (ofNat F q) b') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨1, 1, 0, 0, ?_, one_ne_zero, one_ne_zero, ?_⟩
    · rw [id_eta, aff_eta]
    · simp
  · rintro A B ⟨a, b, u, v, rfl, ha, hb, hab⟩ ⟨a', b', u', v', rfl, ha', hb', hab'⟩
    have ha0 : a ≠ (0 : F.K) := ha
    have hb0 : b ≠ (0 : F.K) := hb
    have ha0' : a' ≠ (0 : F.K) := ha'
    have hb0' : b' ≠ (0 : F.K) := hb'
    refine ⟨a * a', b * b', a * u' + u, b * v' + v, ?_, mul_ne_zero ha0 ha0', mul_ne_zero hb0 hb0', ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mat3Mul, aff_eta]
    · simp only [pow_eq] at hab hab' ⊢
      rw [mul_pow, mul_pow, hab, hab']
  · rintro A ⟨a, b, u, v, rfl, ha, hb, hab⟩
    have ha0 : a ≠ (0 : F.K) := ha
    have hb0 : b ≠ (0 : F.K) := hb
    refine ⟨affineMat3 F a⁻¹ b⁻¹ (-(a⁻¹ * u)) (-(b⁻¹ * v)),
      ⟨a⁻¹, b⁻¹, -(a⁻¹ * u), -(b⁻¹ * v), rfl, inv_ne_zero ha0, inv_ne_zero hb0, ?_⟩, ?_, ?_⟩
    · simp only [pow_eq] at hab ⊢
      rw [inv_pow, inv_pow, hab]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mat3Mul, aff_eta, id_eta, ha0, hb0]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mat3Mul, aff_eta, id_eta, ha0, hb0]
  · intro a' b'
    rw [dual_pow, dual_pow]
    simp only [Dual.mk.injEq, true_and]

/-! ### Part 5 -/

theorem part5 (F : OrderedFieldData) :
      (∀ u, heisBracket F u u = vec3Zero F) ∧
      (∀ u v w, heisBracket F u (heisBracket F v w) = vec3Zero F) ∧
      (∀ v, (∀ w, heisBracket F v w = vec3Zero F) ↔ v.c0 = F.zero ∧ v.c1 = F.zero) ∧
      (∀ v, mat3Mul F (heisAd F v) (heisAd F v) = mat3Zero F) ∧
      (∀ u v, mat3Mul F (heisExpAd F u) (heisExpAd F v) = heisExpAd F (vec3Add F u v)) ∧
      (∀ v, mat3Sub F (heisExpAd F v) (mat3Id F) = heisAd F v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    apply vext <;> simp [heisBracket, vec3Zero] <;> ring
  · intro u v w
    apply vext <;> simp [heisBracket, vec3Zero]
  · intro v
    constructor
    · intro h
      have a := congrArg Vec3.c2 (h ⟨F.zero, F.one, F.zero⟩)
      have b := congrArg Vec3.c2 (h ⟨F.one, F.zero, F.zero⟩)
      simp only [heisBracket, vec3Zero, es, em, ez, eo] at a b
      refine ⟨?_, ?_⟩
      · show v.c0 = (0 : F.K)
        linear_combination a
      · show v.c1 = (0 : F.K)
        linear_combination -b
    · rintro ⟨h0, h1⟩ w
      have h0' : v.c0 = (0 : F.K) := h0
      have h1' : v.c1 = (0 : F.K) := h1
      apply vext <;> simp [heisBracket, vec3Zero, h0', h1']
  · intro v
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Mul, heis_eta, mat3Zero]
  · intro u v
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Mul, heisExpAd, mat3Add, heis_eta, id_eta, vec3Add] <;> ring
  · intro v
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Sub, heisExpAd, mat3Add, heis_eta, id_eta]

/-! ### Part 6 -/

theorem mul3_eq (F : OrderedFieldData) (A B : Mat3 F.K) :
    (mat3Mul F A B : Matrix (Fin 3) (Fin 3) F.K) = Matrix.of A * Matrix.of B := by
  funext i j
  simp [mat3Mul, Matrix.mul_apply, Fin.sum_univ_three]

theorem det3_eq (F : OrderedFieldData) (A : Mat3 F.K) :
    det3 F A = (Matrix.of A).det := by
  rw [Matrix.det_fin_three]
  simp [det3]
  ring

theorem cube_one (F : OrderedFieldData) (r : F.K) (hr : r ^ 3 = 1) : r = 1 := by
  have h3 : (r - 1) * (r ^ 2 + r + 1) = 0 := by linear_combination hr
  have hp : 0 < r ^ 2 + r + 1 := by nlinarith [sq_nonneg (2 * r + 1)]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linear_combination h4
  · exact absurd h4 hp.ne'

theorem center3 (F : OrderedFieldData) (A : Mat3 F.K) (hdet : det3 F A = F.one)
    (h : ∀ B : Mat3 F.K, det3 F B = F.one → mat3Mul F A B = mat3Mul F B A) :
    A = mat3Id F := by
  have hd : (Matrix.of A).det = 1 := by
    rw [← det3_eq]
    exact hdet
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix.SpecialLinearGroup (Fin 3) F.K, A'.1 = Matrix.of A :=
    ⟨⟨_, hd⟩, rfl⟩
  have hc : A' ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F.K) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    have hg : det3 F (g : Matrix (Fin 3) (Fin 3) F.K) = F.one := (det3_eq F _).trans g.det_coe
    have h1 : Matrix.of A * (g : Matrix (Fin 3) (Fin 3) F.K)
        = (g : Matrix (Fin 3) (Fin 3) F.K) * Matrix.of A :=
      (mul3_eq F _ _).symm.trans ((h _ hg).trans (mul3_eq F _ _))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hA']
    exact h1.symm
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr3 : r ^ 3 = 1 := by simpa using hr
  have hr1 : r = 1 := cube_one F r hr3
  funext i j
  have e : (Matrix.diagonal (fun _ => r) : Matrix (Fin 3) (Fin 3) F.K) i j = A i j :=
    congrFun (congrFun (hA.trans hA') i) j
  simp only [Matrix.diagonal_apply] at e
  simp only [mat3Id, ez, eo]
  rw [← e, hr1]

theorem center2 (F : OrderedFieldData) (M : Mat2 F.K) (hdet : det2 F M = F.one)
    (h : ∀ N : Mat2 F.K, det2 F N = F.one → mat2Mul F M N = mat2Mul F N M) :
    M = mat2Id F ∨ M = mat2Neg F (mat2Id F) := by
  obtain ⟨a, b, c, d⟩ := M
  have h1 := h ⟨1, 1, 0, 1⟩ (by simp [det2])
  have h2 := h ⟨1, 0, 1, 1⟩ (by simp [det2])
  simp only [mat2Mul, Mat2.mk.injEq, ea, em] at h1 h2
  simp only [det2, es, em, eo] at hdet
  obtain ⟨h11, h12, h13, h14⟩ := h1
  obtain ⟨h21, h22, h23, h24⟩ := h2
  have hc : c = 0 := by linear_combination -h11
  have hb : b = 0 := by linear_combination h21
  have had : a = d := by linear_combination h12
  have haa : (a - 1) * (a + 1) = 0 := by
    rw [hb, hc, ← had] at hdet
    linear_combination hdet
  rcases mul_eq_zero.mp haa with h4 | h4
  · left
    have h5 : a = 1 := by linear_combination h4
    simp only [mat2Id, Mat2.mk.injEq, ez, eo]
    exact ⟨h5, hb, hc, by rw [← had]; exact h5⟩
  · right
    have h5 : a = -1 := by linear_combination h4
    simp only [mat2Neg, mat2Id, Mat2.mk.injEq, ez, eo, en]
    exact ⟨h5, by rw [hb, neg_zero], by rw [hc, neg_zero], by rw [← had]; exact h5⟩

theorem sl2part (F : OrderedFieldData) :
       det3 F (mat3Diag F (F.neg F.one) F.one (F.neg F.one)) = F.one ∧
       (∀ u v, mat3Act F (mat3Diag F (F.neg F.one) F.one (F.neg F.one)) (sl2VecBracket F u v) =
               sl2VecBracket F (mat3Act F (mat3Diag F (F.neg F.one) F.one (F.neg F.one)) u)
                 (mat3Act F (mat3Diag F (F.neg F.one) F.one (F.neg F.one)) v)) ∧
       (∀ v, sl2KillingQuad F (mat3Act F (mat3Diag F (F.neg F.one) F.one (F.neg F.one)) v) =
          sl2KillingQuad F v) ∧
       (∀ M : Mat2 F.K, det2 F M = F.one →
         ¬ (mat2Mul F M (sl2Basis1 F) = mat2Mul F (mat2Neg F (sl2Basis1 F)) M ∧
            mat2Mul F M (sl2Basis2 F) = mat2Mul F (sl2Basis2 F) M ∧
            mat2Mul F M (sl2Basis3 F) = mat2Mul F (mat2Neg F (sl2Basis3 F)) M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [det3, diag_eta]
  · intro u v
    apply vext <;> simp [mat3Act, sl2VecBracket, diag_eta] <;> ring
  · intro v
    simp [sl2KillingQuad, mat3Act, diag_eta]
  · rintro ⟨a, b, c, d⟩ hdet ⟨h1, h2, _⟩
    simp only [mat2Mul, mat2Neg, sl2Basis1, sl2Basis2, Mat2.mk.injEq, ea, em, en, ez, eo] at h1 h2
    simp only [det2, es, em, eo] at hdet
    have ha : a = 0 := by linear_combination (1 / 2 : F.K) * h1.1
    have hd : d = 0 := by linear_combination (-1 / 2 : F.K) * h1.2.2.2
    have hbc : b = c := by linear_combination h2.1
    rw [ha, hd, hbc] at hdet
    nlinarith [mul_self_nonneg c]

end OMA.P_mo_417725

/-- Equip the abstract ordered-field data with Mathlib's ordered `Field` structure, compute each matrix/vector identity with `ring`, use `Q`-relations for the replica criterion, the reals with `sqrt 2` as the irrational witness, and Mathlib's description of the centre of `SL_n` for the semisimple part. -/
theorem OMA.solution : type_of% @OMA.S_mo_417725.main :=
  ⟨fun F α hα => OMA.P_mo_417725.part1 F α hα,
   fun F α hα => OMA.P_mo_417725.part2 F α hα,
   OMA.P_mo_417725.part3,
   fun F p q => OMA.P_mo_417725.part4 F p q,
   fun F => OMA.P_mo_417725.part5 F,
   fun F => ⟨OMA.P_mo_417725.center3 F, OMA.P_mo_417725.center2 F, OMA.P_mo_417725.sl2part F⟩⟩
