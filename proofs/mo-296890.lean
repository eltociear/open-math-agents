import OMAStatements.S_mo_296890
import Mathlib

namespace OMA.P_mo_296890

theorem det4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  have e1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have e2 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have e3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have s00 : (Fin.succAbove (0 : Fin 4) (0 : Fin 3)) = 1 := rfl
  have s01 : (Fin.succAbove (0 : Fin 4) (1 : Fin 3)) = 2 := rfl
  have s02 : (Fin.succAbove (0 : Fin 4) (2 : Fin 3)) = 3 := rfl
  have s10 : (Fin.succAbove (1 : Fin 4) (0 : Fin 3)) = 0 := rfl
  have s11 : (Fin.succAbove (1 : Fin 4) (1 : Fin 3)) = 2 := rfl
  have s12 : (Fin.succAbove (1 : Fin 4) (2 : Fin 3)) = 3 := rfl
  have s20 : (Fin.succAbove (2 : Fin 4) (0 : Fin 3)) = 0 := rfl
  have s21 : (Fin.succAbove (2 : Fin 4) (1 : Fin 3)) = 1 := rfl
  have s22 : (Fin.succAbove (2 : Fin 4) (2 : Fin 3)) = 3 := rfl
  have s30 : (Fin.succAbove (3 : Fin 4) (0 : Fin 3)) = 0 := rfl
  have s31 : (Fin.succAbove (3 : Fin 4) (1 : Fin 3)) = 1 := rfl
  have s32 : (Fin.succAbove (3 : Fin 4) (2 : Fin 3)) = 2 := rfl
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, e1, e2, e3,
    s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, v0, v1, v2, v3]
  ring

theorem pf_det {R : Type*} [CommRing R] (Ω : Matrix (Fin 4) (Fin 4) R)
    (hs : ∀ i j, Ω j i = -Ω i j) (hd : ∀ i, Ω i i = 0) :
    Ω.det = (Ω 0 1 * Ω 2 3 - Ω 0 2 * Ω 1 3 + Ω 0 3 * Ω 1 2) ^ 2 := by
  rw [det4]
  simp only [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, hd 0, hd 1, hd 2, hd 3]
  ring

set_option maxHeartbeats 1600000 in
theorem pf_conj {R : Type*} [CommRing R] (Ω Q : Matrix (Fin 4) (Fin 4) R)
    (hs : ∀ i j, Ω j i = -Ω i j) (hd : ∀ i, Ω i i = 0) :
    (Q.transpose * Ω * Q) 0 1 * (Q.transpose * Ω * Q) 2 3
      - (Q.transpose * Ω * Q) 0 2 * (Q.transpose * Ω * Q) 1 3
      + (Q.transpose * Ω * Q) 0 3 * (Q.transpose * Ω * Q) 1 2 =
    Q.det * (Ω 0 1 * Ω 2 3 - Ω 0 2 * Ω 1 3 + Ω 0 3 * Ω 1 2) := by
  rw [det4]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  simp only [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, hd 0, hd 1, hd 2, hd 3]
  ring

theorem sum_sq {F : Type*} [Field F] [CharZero F] (n : ℕ) (κ : Fin n → F) :
    ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 =
      2 * (((n : F) - 1) * (∑ i : Fin n, κ i) ^ 2 -
        2 * (n : F) * (((∑ i : Fin n, κ i) ^ 2 - ∑ i : Fin n, (κ i) ^ 2) / 2)) := by
  have h : ∀ i j, (κ i - κ j) ^ 2 = κ i ^ 2 - 2 * κ i * κ j + κ j ^ 2 := by
    intro i j; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end OMA.P_mo_296890

open OMA.P_mo_296890

/-- The 4×4 determinant is expanded along the first row, making both Pfaffian identities polynomial
identities checked by `ring`; the remaining parts are linear arithmetic in an ordered field plus
the identity `∑ᵢ∑ⱼ(κᵢ-κⱼ)² = 2(n-1)c₁² - 4n c₂`. -/
theorem OMA.solution : type_of% @OMA.S_mo_296890.main := by
  intro F _ _ _
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro Ω hΩ
    have hs : ∀ i j, Ω j i = -Ω i j := fun i j => by
      have h := congrFun (congrFun hΩ i) j
      simpa using h
    have hd : ∀ i, Ω i i = 0 := fun i => by
      have h := hs i i
      linarith
    exact ⟨pf_det Ω hs hd, fun Q => pf_conj Ω Q hs hd⟩
  · intro wPos wNeg rho s hP hN
    dsimp only
    have hs : 0 ≤ s ^ 2 / 6 := by positivity
    refine ⟨by ring, ?_⟩
    intro hrho
    subst hrho
    have e : wPos + wNeg + 2 * 0 + s ^ 2 / 6 - 4 * (0 + s ^ 2 / 4) + s ^ 2 = wPos + wNeg + s ^ 2 / 6 := by
      ring
    rw [e]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · constructor
      · intro h
        have h1 : wPos = 0 := by linarith
        have h2 : wNeg = 0 := by linarith
        have h3 : s ^ 2 / 6 = 0 := by linarith
        have h4 : s ^ 2 = 0 := by linarith
        exact ⟨h1, h2, pow_eq_zero_iff (two_ne_zero) |>.mp h4⟩
      · rintro ⟨rfl, rfl, rfl⟩
        ring
    · rw [abs_le]
      constructor <;> linarith
    · constructor
      · intro h
        rcases abs_cases (wPos - wNeg) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 : wNeg = 0 := by linarith
          have h4 : s ^ 2 = 0 := by linarith
          exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h4, Or.inr h3⟩
        · have h3 : wPos = 0 := by linarith
          have h4 : s ^ 2 = 0 := by linarith
          exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h4, Or.inl h3⟩
      · rintro ⟨rfl, rfl | rfl⟩
        · rw [zero_sub, abs_neg, abs_of_nonneg hN]; ring
        · rw [sub_zero, abs_of_nonneg hP]; ring
  · exact ⟨0, 0, 3, 6, le_refl _, le_refl _, by norm_num, by norm_num, by norm_num⟩
  · intro c hc
    exact ⟨c + 2, 0, 1, 0, by linarith, le_refl _, by norm_num, by ring⟩
  · intro n κ
    dsimp only
    have key := sum_sq n κ
    refine ⟨key.symm, ?_, ?_⟩
    · have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      rw [key] at h0
      linarith
    · constructor
      · intro h
        have h0 : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 = 0 := by
          rw [key]; linarith
        intro i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (κ i - κ j)))).1 h0 i (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (κ i - κ j))).1 h1 j (Finset.mem_univ _)
        exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h2)
      · intro h
        have h0 : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by
            rw [h i j, sub_self]; ring))
        rw [key] at h0
        linarith
  · intro rSq ricSq s
    ring
  · exact ⟨-1, 0, 1, by norm_num, by norm_num⟩
