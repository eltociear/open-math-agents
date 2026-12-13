import OMAStatements.S_mo_208854
import Mathlib

namespace OMA.P_mo_208854

/-- The bilinear character on bit vectors. -/
def chi (k : ℕ) (x y : Fin k → Bool) : ℝ := ∏ i : Fin k, if (x i && y i) then (-1 : ℝ) else 1

/-- Local factor of the Fourier sum at coordinate `i`. -/
def G (k : ℕ) (ξ : (Fin k → Bool) × (Fin k → Bool)) (i : Fin k) (b : Bool × Bool) : ℝ :=
  (if (b.1 && b.2) then (-1 : ℝ) else 1) * (if (ξ.1 i && b.1) then (-1 : ℝ) else 1) *
    (if (ξ.2 i && b.2) then (-1 : ℝ) else 1)

lemma abs_chi (k : ℕ) (x y : Fin k → Bool) : |chi k x y| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> simp

lemma local_sum (k : ℕ) (ξ : (Fin k → Bool) × (Fin k → Bool)) (i : Fin k) :
    |∑ b : Bool × Bool, G k ξ i b| = 2 := by
  unfold G
  generalize ξ.1 i = α
  generalize ξ.2 i = β
  cases α <;> cases β <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

lemma big_sum (k : ℕ) (ξ : (Fin k → Bool) × (Fin k → Bool)) :
    |∑ q : (Fin k → Bool) × (Fin k → Bool), chi k q.1 q.2 * chi k ξ.1 q.1 * chi k ξ.2 q.2|
      = 2 ^ k := by
  have h1 : ∀ q : (Fin k → Bool) × (Fin k → Bool),
      chi k q.1 q.2 * chi k ξ.1 q.1 * chi k ξ.2 q.2 = ∏ i, G k ξ i (q.1 i, q.2 i) := by
    intro q
    unfold chi
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  rw [Fintype.sum_congr _ _ h1]
  have h2 : ∑ q : (Fin k → Bool) × (Fin k → Bool), ∏ i, G k ξ i (q.1 i, q.2 i) =
      ∑ h : Fin k → Bool × Bool, ∏ i, G k ξ i (h i) :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ (fun q => rfl)
  rw [h2, ← Fintype.prod_sum, Finset.abs_prod]
  simp only [local_sum]
  simp

lemma four_pow (k : ℕ) : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

lemma fhat_abs (k : ℕ) (ξ : (Fin k → Bool) × (Fin k → Bool)) :
    |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
      chi k q.1 q.2 * chi k ξ.1 q.1 * chi k ξ.2 q.2| = ((2 : ℝ) ^ k)⁻¹ := by
  rw [abs_mul, big_sum, abs_inv, abs_of_pos (by positivity), four_pow]
  field_simp

lemma sumc (k : ℕ) (c : ℝ) :
    ∑ _q : (Fin k → Bool) × (Fin k → Bool), c = 4 ^ k * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [four_pow]

end OMA.P_mo_208854

open OMA.P_mo_208854 in
/-- Exponent identities by algebra; the Fourier sum factorises over coordinates into local sums ±2, so |f̂| = 2^{-k}, and all norms are explicit powers of 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ h0 h1 r p
  have h2' : 0 < 2 - θ := by linarith
  have h2 : (2 : ℝ) - θ ≠ 0 := h2'.ne'
  have hθ : θ ≠ 0 := h0.ne'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show 1 < 2 / (2 - θ)
    rw [lt_div_iff₀ h2']; linarith
  · show 2 / (2 - θ) < 2
    rw [div_lt_iff₀ h2']; linarith
  · show 2 < 2 / θ
    rw [lt_div_iff₀ h0]; linarith
  · show 1 / (2 / (2 - θ)) = (1 - θ) / 1 + θ / 2
    field_simp; ring
  · show 1 / (2 / (2 - θ)) + 1 / (2 / θ) = 1
    field_simp; ring
  · intro k chi' f fhat
    refine ⟨?_, ?_, ?_⟩
    · show (((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
        |chi k q.1 q.2| ^ p) ^ (1 / p) = 1
      simp only [abs_chi, Real.one_rpow]
      rw [sumc, mul_one, inv_mul_cancel₀ (by positivity), Real.one_rpow]
    · show (∑ ξ : (Fin k → Bool) × (Fin k → Bool),
          |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
            chi k q.1 q.2 * chi k ξ.1 q.1 * chi k ξ.2 q.2| ^ 2) =
        ((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), |chi k q.1 q.2| ^ 2
      simp only [fhat_abs, abs_chi, one_pow]
      rw [sumc, sumc, four_pow]
      field_simp
    · show (∑ ξ : (Fin k → Bool) × (Fin k → Bool),
          |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
            chi k q.1 q.2 * chi k ξ.1 q.1 * chi k ξ.2 q.2| ^ r) ^ (1 / r) =
        (2 : ℝ) ^ ((k : ℝ) * (1 - θ))
      simp only [fhat_abs]
      rw [sumc]
      have e4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * (k : ℝ)) := by
        rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          pow_mul]
        norm_num
      have e2 : ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [e4, e2, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      show (2 * (k : ℝ) + -(k : ℝ) * (2 / (2 - θ))) * (1 / (2 / (2 - θ))) = (k : ℝ) * (1 - θ)
      field_simp
      ring
  · intro C
    have hb : 1 < (2 : ℝ) ^ (1 - θ) := Real.one_lt_rpow (by norm_num) (by linarith)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hb
    refine ⟨n, ?_⟩
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact hn
