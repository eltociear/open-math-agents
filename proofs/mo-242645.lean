import OMAStatements.S_mo_242645
import Mathlib

namespace OMA.P_mo_242645

variable {K : Type} [Field K]

/-- cyclic successor on `Fin n` -/
def nx (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h : (i : ℕ) + 1 < n then ⟨i + 1, h⟩ else ⟨0, by omega⟩

def dn (n : ℕ) (ϖ : K) (i : Fin n) : K := if (i : ℕ) + 1 < n then 1 else ϖ

def P (n : ℕ) (hn : 2 ≤ n) (ϖ : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = nx n hn i then dn n ϖ i else 0

def Q (n : ℕ) (hn : 2 ≤ n) (ϖ : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = nx n hn j then (dn n ϖ j)⁻¹ else 0

def IsIw (O : Subring K) (ϖ : K) (n : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, A i j ∈ O) ∧ (∀ i j : Fin n, j < i → ∃ r ∈ O, A i j = ϖ * r)

variable (n : ℕ) (hn : 2 ≤ n) (ϖ : K)

lemma nx_lt {i : Fin n} (h : (i : ℕ) + 1 < n) : ((nx n hn i : Fin n) : ℕ) = i + 1 := by
  unfold nx; rw [dif_pos h]

lemma nx_ge {i : Fin n} (h : ¬ (i : ℕ) + 1 < n) : ((nx n hn i : Fin n) : ℕ) = 0 := by
  unfold nx; rw [dif_neg h]

lemma dn_lt {i : Fin n} (h : (i : ℕ) + 1 < n) : dn n ϖ i = 1 := if_pos h

lemma dn_ge {i : Fin n} (h : ¬ (i : ℕ) + 1 < n) : dn n ϖ i = ϖ := if_neg h

lemma nx_inj : Function.Injective (nx n hn) := by
  intro i j hij
  have e := congrArg Fin.val hij
  have := i.2
  have := j.2
  by_cases hi : (i : ℕ) + 1 < n
  · by_cases hj : (j : ℕ) + 1 < n
    · rw [nx_lt n hn hi, nx_lt n hn hj] at e
      exact Fin.ext (by omega)
    · rw [nx_lt n hn hi, nx_ge n hn hj] at e
      exact absurd e (by omega)
  · by_cases hj : (j : ℕ) + 1 < n
    · rw [nx_ge n hn hi, nx_lt n hn hj] at e
      exact absurd e (by omega)
    · exact Fin.ext (by omega)

lemma dn_ne (hϖ : ϖ ≠ 0) (i : Fin n) : dn n ϖ i ≠ 0 := by
  unfold dn
  split_ifs
  · exact one_ne_zero
  · exact hϖ

lemma P_mul (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (P n hn ϖ * M) i j = dn n ϖ i * M (nx n hn i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (nx n hn i)]
  · simp [P]
  · intro l _ hl
    simp [P, hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_Q (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (M * Q n hn ϖ) i j = M i (nx n hn j) * (dn n ϖ j)⁻¹ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (nx n hn j)]
  · simp [Q]
  · intro l _ hl
    simp [Q, hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma PQ (hϖ : ϖ ≠ 0) : P n hn ϖ * Q n hn ϖ = 1 := by
  ext i j
  rw [P_mul, Matrix.one_apply]
  show dn n ϖ i * (if nx n hn i = nx n hn j then (dn n ϖ j)⁻¹ else 0) = _
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_inv_cancel₀ (dn_ne n ϖ hϖ i)]
  · rw [if_neg (fun e => h (nx_inj n hn e)), mul_zero, if_neg h]

lemma Ppow : ∀ m : ℕ, m ≤ n → ∀ i j : Fin n,
    (P n hn ϖ ^ m) i j =
      if (i : ℕ) + m = j then 1 else if (i : ℕ) + m = j + n then ϖ else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ i j
    have := i.2
    have := j.2
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      rw [if_neg h, if_neg (by omega), if_neg (by omega)]
  | succ m ih =>
    intro hm i j
    have := i.2
    have := j.2
    rw [pow_succ', P_mul, ih (by omega)]
    by_cases h : (i : ℕ) + 1 < n
    · rw [dn_lt n ϖ h, nx_lt n hn h, one_mul]
      simp only [show (i : ℕ) + 1 + m = i + (m + 1) by omega]
    · rw [dn_ge n ϖ h, nx_ge n hn h]
      by_cases hj : m = (j : ℕ)
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), mul_one]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          mul_zero]

lemma Ppow_n : P n hn ϖ ^ n = ϖ • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  have := i.2
  have := j.2
  rw [Ppow n hn ϖ n le_rfl, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    rw [if_neg (by omega), if_pos rfl, if_pos rfl, mul_one]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    rw [if_neg (by omega), if_neg (by omega), if_neg h, mul_zero]

lemma conj (O : Subring K) (hϖO : ϖ ∈ O) (hϖ : ϖ ≠ 0) (A : Matrix (Fin n) (Fin n) K)
    (hA : IsIw O ϖ n A) : IsIw O ϖ n (P n hn ϖ * A * Q n hn ϖ) := by
  obtain ⟨h1, h2⟩ := hA
  have entry : ∀ i j, (P n hn ϖ * A * Q n hn ϖ) i j
      = dn n ϖ i * A (nx n hn i) (nx n hn j) * (dn n ϖ j)⁻¹ := by
    intro i j
    rw [mul_Q, P_mul]
  constructor
  · intro i j
    rw [entry]
    by_cases hi : (i : ℕ) + 1 < n
    · by_cases hj : (j : ℕ) + 1 < n
      · rw [dn_lt n ϖ hi, dn_lt n ϖ hj, one_mul, inv_one, mul_one]
        exact h1 _ _
      · obtain ⟨r, hr, e⟩ := h2 (nx n hn i) (nx n hn j)
          (Fin.lt_def.2 (by rw [nx_lt n hn hi, nx_ge n hn hj]; omega))
        rw [dn_lt n ϖ hi, dn_ge n ϖ hj, e, one_mul]
        have : ϖ * r * ϖ⁻¹ = r := by field_simp
        rw [this]
        exact hr
    · by_cases hj : (j : ℕ) + 1 < n
      · rw [dn_ge n ϖ hi, dn_lt n ϖ hj, inv_one, mul_one]
        exact O.mul_mem hϖO (h1 _ _)
      · rw [dn_ge n ϖ hi, dn_ge n ϖ hj]
        have : ϖ * A (nx n hn i) (nx n hn j) * ϖ⁻¹ = A (nx n hn i) (nx n hn j) := by
          field_simp
        rw [this]
        exact h1 _ _
  · intro i j hji
    have hji' : (j : ℕ) < i := Fin.lt_def.1 hji
    have := i.2
    have hj : (j : ℕ) + 1 < n := by omega
    rw [entry]
    by_cases hi : (i : ℕ) + 1 < n
    · obtain ⟨r, hr, e⟩ := h2 (nx n hn i) (nx n hn j)
        (Fin.lt_def.2 (by rw [nx_lt n hn hi, nx_lt n hn hj]; omega))
      exact ⟨r, hr, by rw [dn_lt n ϖ hi, dn_lt n ϖ hj, one_mul, inv_one, mul_one, e]⟩
    · exact ⟨A (nx n hn i) (nx n hn j), h1 _ _,
        by rw [dn_ge n ϖ hi, dn_lt n ϖ hj, inv_one, mul_one]⟩

lemma nx01 : nx n hn ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext
  rw [nx_lt n hn (show ((⟨0, by omega⟩ : Fin n) : ℕ) + 1 < n by show 0 + 1 < n; omega)]

lemma P01 : P n hn ϖ ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  show (if (⟨1, by omega⟩ : Fin n) = nx n hn ⟨0, by omega⟩ then dn n ϖ ⟨0, by omega⟩ else 0) = 1
  rw [if_pos (nx01 n hn).symm]
  exact dn_lt n ϖ (show ((⟨0, by omega⟩ : Fin n) : ℕ) + 1 < n by show 0 + 1 < n; omega)

end OMA.P_mo_242645

open OMA.P_mo_242645
/-- `Π` = cyclic shift with one entry `ϖ`: `Π^m` is computed entrywise by induction, conjugation by `Π` shifts indices cyclically and rescales by `ϖ^{±1}` exactly where the Iwahori condition allows, and `cΠ ∈ I` would force `ϖ⁻¹ ∈ O`. -/
theorem OMA.solution : type_of% @OMA.S_mo_242645.main := by
  intro K _ O ϖ hϖO hϖ0 hinv n hn isIwahori Iwahori
  obtain ⟨Pi, hPi1, hPi2⟩ : ∃ Pi : Matrix.GeneralLinearGroup (Fin n) K,
      Pi.1 = P n hn ϖ ∧ Pi⁻¹.1 = Q n hn ϖ :=
    ⟨⟨P n hn ϖ, Q n hn ϖ, PQ n hn ϖ hϖ0, mul_eq_one_comm.1 (PQ n hn ϖ hϖ0)⟩, rfl, rfl⟩
  refine ⟨Pi, ?_, ?_, ?_⟩
  · rw [hPi1]
    exact Ppow_n n hn ϖ
  · intro A hA
    have hA' : IsIw O ϖ n A.1 ∧ IsIw O ϖ n A⁻¹.1 := hA
    have e1 : (Pi * A * Pi⁻¹).1 = P n hn ϖ * A.1 * Q n hn ϖ := by
      rw [Units.val_mul, Units.val_mul, hPi1, hPi2]
    have e2 : (Pi * A * Pi⁻¹)⁻¹.1 = P n hn ϖ * A⁻¹.1 * Q n hn ϖ := by
      rw [show (Pi * A * Pi⁻¹)⁻¹ = Pi * A⁻¹ * Pi⁻¹ by group, Units.val_mul, Units.val_mul,
        hPi1, hPi2]
    have goal' : IsIw O ϖ n (Pi * A * Pi⁻¹).1 ∧ IsIw O ϖ n (Pi * A * Pi⁻¹)⁻¹.1 := by
      rw [e1, e2]
      exact ⟨conj n hn ϖ O hϖO hϖ0 _ hA'.1, conj n hn ϖ O hϖO hϖ0 _ hA'.2⟩
    exact goal'
  · intro c A hA hcA
    have hA' : IsIw O ϖ n A.1 ∧ IsIw O ϖ n A⁻¹.1 := hA
    rw [hPi1] at hcA
    have hent : (c • P n hn ϖ) ⟨0, by omega⟩ ⟨1, by omega⟩ = c := by
      rw [Matrix.smul_apply, P01, smul_eq_mul, mul_one]
    have hc : c ∈ O := by
      have := hA'.1.1 ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [← hcA, hent] at this
      exact this
    have h1 : (A⁻¹.1 * A.1) ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
      rw [Units.inv_mul]
      simp
    rw [← hcA, Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩, hent] at h1
    · obtain ⟨r, hr, e⟩ := hA'.2.2 ⟨1, by omega⟩ ⟨0, by omega⟩
        (Fin.lt_def.2 (by show (0 : ℕ) < 1; norm_num))
      rw [e] at h1
      have h2 : ϖ * (r * c) = 1 := by rw [← mul_assoc]; exact h1
      apply hinv
      rw [← eq_inv_of_mul_eq_one_right h2]
      exact O.mul_mem hr hc
    · intro l _ hl
      have hne : (⟨1, by omega⟩ : Fin n) ≠ nx n hn l :=
        fun e => hl (nx_inj n hn (by rw [← e, nx01]))
      rw [Matrix.smul_apply]
      show _ * (c • (if (⟨1, by omega⟩ : Fin n) = nx n hn l then dn n ϖ l else 0)) = 0
      rw [if_neg hne, smul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
