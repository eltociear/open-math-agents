import OMAStatements.S_mo_361138
import Mathlib
open OMA.S_mo_361138 in
/-- Arithmetic for part 1; diagonal factorizations, Laplace expansion along column/row 0 and a row operation for the determinant identities; explicit chart lift. -/
theorem OMA.solution : type_of% @OMA.S_mo_361138.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n a m k hm hk ha hmn
    have h1 : n + 1 ≤ ∑ i, k i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) => hk i)
      simpa using this
    have hle : a + 1 ≤ (a + 1) * m := Nat.le_mul_of_pos_right _ hm
    have hA : a = n := by omega
    subst hA
    refine ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) (hmn.trans (mul_one _).symm), ?_⟩
    intro i
    by_contra hne
    have hlt : 1 < k i := by have := hk i; omega
    have := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (a+1)))) => hk j)
      ⟨i, Finset.mem_univ _, hlt⟩
    simp at this
    omega
  · intro R _ n t k h dh_t dh_u hk
    have hsum : ∑ i, (k i - 1) + (n + 1) = ∑ i, k i := by
      have : ∑ i : Fin (n+1), ((k i - 1) + 1) = ∑ i, k i :=
        Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hk i))
      rw [← this, Finset.sum_add_distrib]; simp
    have hM : weightedPullbackJac t k h dh_t dh_u =
        Matrix.diagonal (fun i => t ^ (k i - 1)) * (weightedReducedJac t k h dh_t dh_u *
          Matrix.diagonal (Fin.cases (1 : R) (fun _ => t))) := by
      ext i j
      obtain ⟨e, he⟩ : ∃ e, k i = e + 1 := ⟨k i - 1, by have := hk i; omega⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [weightedPullbackJac, weightedReducedJac, Matrix.diagonal_mul, Matrix.mul_diagonal,
          he, pow_succ]
        ring
      · simp [weightedPullbackJac, weightedReducedJac, Matrix.diagonal_mul, Matrix.mul_diagonal,
          he, pow_succ]
        ring
    have hdet : (weightedPullbackJac t k h dh_t dh_u).det =
        t ^ ((∑ i, k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det := by
      have hD : ∏ i : Fin (n+1), (Fin.cases (1 : R) (fun _ => t) i : R) = t ^ n := by
        rw [Fin.prod_univ_succ]; simp
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hD,
        Finset.prod_pow_eq_pow_sum, show (∑ i, k i) - 1 = ∑ i, (k i - 1) + n by omega, pow_add]
      ring
    refine ⟨hdet, ?_⟩
    rintro ⟨i, hi⟩
    have := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) => hk j)
      ⟨i, Finset.mem_univ _, (by omega : 1 < k i)⟩
    simp at this
    rw [hdet]
    exact Dvd.dvd.mul_right (pow_dvd_pow t (by omega)) _
  · intro R _ n h dh_u hu
    obtain ⟨u, hu⟩ := hu
    refine ⟨fun i => (↑u⁻¹ : R) * ((-1) ^ (i : ℕ) *
      ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det), ?_⟩
    have hd := Matrix.det_succ_column_zero (leadingJac h dh_u)
    have h0 : ∀ i, leadingJac h dh_u i 0 = h i := fun i => by simp [leadingJac]
    calc ∑ i : Fin (n+1), (↑u⁻¹ : R) * ((-1) ^ (i : ℕ) *
          ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det) * h i
        = (↑u⁻¹ : R) * ∑ i : Fin (n+1), (-1) ^ (i : ℕ) * leadingJac h dh_u i 0 *
          ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [h0]; ring
      _ = (↑u⁻¹ : R) * u := by rw [← hd, hu]
      _ = 1 := Units.inv_mul u
  · intro R _ n h h0inv dw_t dh_u hinv
    set L := leadingJac h dh_u with hLdef
    set B := blowupFactorJac h h0inv dw_t dh_u with hBdef
    let c : Fin (n+1) → R := Fin.cases 0 (fun i => h i.succ * h0inv)
    let L2 : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => L i j - c i * L 0 j
    have hL : L.det = L2.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
      (by intro i j; simp only [L2, c, Matrix.of_apply, Fin.cases_zero, zero_mul, sub_zero]; ring)
    have e : ∀ x : R, x - x * h0inv * h 0 = 0 := fun x => by
      rw [mul_assoc, mul_comm h0inv, hinv, mul_one, sub_self]
    have hL2 : L2.det = h 0 * (L2.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∀ i : Fin n, L2 i.succ 0 = 0 := fun i => by
        simp only [L2, c, L, Matrix.of_apply, Fin.cases_succ, leadingJac, Fin.cases_zero]
        exact e _
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero,
        Fin.val_zero, pow_zero, one_mul]
      simp [L2, c, L, leadingJac]
    have hB : B.det = h 0 * (B.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [B, blowupFactorJac]
    have hBs : B.submatrix Fin.succ Fin.succ = h0inv • L2.submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [B, L2, c, L, blowupFactorJac, leadingJac, Matrix.submatrix_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, smul_eq_mul]
      linear_combination (h0inv * dh_u i.succ j) * hinv
    have hpow : h 0 ^ n * h0inv ^ n = 1 := by rw [← mul_pow, hinv, one_pow]
    have key : h 0 ^ n * B.det = L.det := by
      rw [hL, hL2, hB, hBs, Matrix.det_smul, Fintype.card_fin]
      linear_combination (h 0 * (L2.submatrix Fin.succ Fin.succ).det) * hpow
    refine ⟨key, ?_⟩
    have hu0 : IsUnit (h 0) := ⟨⟨h 0, h0inv, hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩
    rw [← key, IsUnit.mul_iff]
    simp [hu0.pow n]
  · intro R _ n t h h0inv hinv hcancel
    refine ⟨(t * h 0, fun i => h0inv * h i.succ), ⟨rfl, fun i => ?_⟩, ?_⟩
    · show t * h 0 * (h0inv * h i.succ) = t * h i.succ
      linear_combination (t * h i.succ) * hinv
    · rintro ⟨y1, y2⟩ ⟨hy1, hy2⟩
      simp only at hy1 hy2
      subst hy1
      refine Prod.ext rfl (funext fun i => ?_)
      have := hcancel (h 0 * y2 i) (h i.succ) (by rw [← hy2 i]; ring)
      show y2 i = h0inv * h i.succ
      rw [← this]
      linear_combination (-(y2 i)) * hinv
