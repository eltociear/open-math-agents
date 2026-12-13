import OMAStatements.S_mo_257458
import Mathlib

namespace OMA.P_mo_257458

open LaurentPolynomial OMA.S_mo_257458

theorem coeff_degTrunc (i j : ℤ) (p : ℤ[T;T⁻¹]) (n : ℤ) :
    (degTrunc i j p).coeff n = if i ≤ n ∧ n ≤ j then p.coeff n else 0 := by
  unfold degTrunc
  simp only [← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finsupp.mem_support_iff]
  by_cases h : i ≤ n ∧ n ≤ j
  · by_cases h0 : p.coeff n = 0 <;> simp [h, h0]
  · simp [h]

theorem degTrunc_of_inRange {i j : ℤ} {a : ℤ[T;T⁻¹]} (ha : InRange i j a) :
    degTrunc i j a = a := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_degTrunc]
  by_cases h : i ≤ n ∧ n ≤ j
  · rw [if_pos h]
  · rw [if_neg h]
    by_contra h0
    exact h (ha n (Ne.symm h0))

theorem inRange_T {i j m : ℤ} (h1 : i ≤ m) (h2 : m ≤ j) : InRange i j (T m) := by
  intro n hn
  rw [T_apply] at hn
  have hmn : m = n := by
    by_contra h
    exact hn (if_neg h)
  subst hmn
  exact ⟨h1, h2⟩

theorem mul_lo {l l' : ℤ} {p q : ℤ[T;T⁻¹]} (hp : ∀ n, p.coeff n ≠ 0 → l ≤ n)
    (hq : ∀ n, q.coeff n ≠ 0 → l' ≤ n) : ∀ n, (p * q).coeff n ≠ 0 → l + l' ≤ n := by
  classical
  intro n hn
  have hmem : n ∈ (p * q).coeff.support := Finsupp.mem_support_iff.mpr hn
  have hsub := AddMonoidAlgebra.support_coeff_mul_subset p q hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hsub
  exact add_le_add (hp a (Finsupp.mem_support_iff.mp ha)) (hq b (Finsupp.mem_support_iff.mp hb))

theorem mul_hi {l l' : ℤ} {p q : ℤ[T;T⁻¹]} (hp : ∀ n, p.coeff n ≠ 0 → n ≤ l)
    (hq : ∀ n, q.coeff n ≠ 0 → n ≤ l') : ∀ n, (p * q).coeff n ≠ 0 → n ≤ l + l' := by
  classical
  intro n hn
  have hmem : n ∈ (p * q).coeff.support := Finsupp.mem_support_iff.mpr hn
  have hsub := AddMonoidAlgebra.support_coeff_mul_subset p q hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hsub
  exact add_le_add (hp a (Finsupp.mem_support_iff.mp ha)) (hq b (Finsupp.mem_support_iff.mp hb))

theorem lemG (i j : ℤ) (p c : ℤ[T;T⁻¹])
    (H : ∀ n, i ≤ n → n ≤ j → ((p - degTrunc i j p) * c).coeff n = 0) :
    degTrunc i j (degTrunc i j p * c) = degTrunc i j (p * c) := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_degTrunc, coeff_degTrunc]
  by_cases h : i ≤ n ∧ n ≤ j
  · rw [if_pos h, if_pos h]
    have h0 := H n h.1 h.2
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  · rw [if_neg h, if_neg h]

theorem coeff_sub_trunc (i j : ℤ) (p : ℤ[T;T⁻¹]) (m : ℤ) :
    (p - degTrunc i j p).coeff m = if i ≤ m ∧ m ≤ j then 0 else p.coeff m := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_degTrunc]
  split_ifs <;> simp

theorem assoc_lo (j : ℤ) (a b c : ℤ[T;T⁻¹]) (ha : InRange 0 j a) (hb : InRange 0 j b)
    (hc : InRange 0 j c) :
    truncMul 0 j (truncMul 0 j a b) c = truncMul 0 j a (truncMul 0 j b c) := by
  have key : ∀ p q : ℤ[T;T⁻¹], (∀ n, p.coeff n ≠ 0 → 0 ≤ n) → (∀ n, q.coeff n ≠ 0 → 0 ≤ n) →
      degTrunc 0 j (degTrunc 0 j p * q) = degTrunc 0 j (p * q) := by
    intro p q hp hq
    apply lemG
    intro n hn1 hn2
    by_contra hne
    have hlo : ∀ m, (p - degTrunc 0 j p).coeff m ≠ 0 → j + 1 ≤ m := by
      intro m hm
      rw [coeff_sub_trunc] at hm
      by_cases hr : 0 ≤ m ∧ m ≤ j
      · rw [if_pos hr] at hm
        exact absurd rfl hm
      · rw [if_neg hr] at hm
        have := hp m hm
        omega
    have := mul_lo hlo hq n hne
    omega
  have la : ∀ n, a.coeff n ≠ 0 → 0 ≤ n := fun n hn => (ha n hn).1
  have lb : ∀ n, b.coeff n ≠ 0 → 0 ≤ n := fun n hn => (hb n hn).1
  have lc : ∀ n, c.coeff n ≠ 0 → 0 ≤ n := fun n hn => (hc n hn).1
  have lab : ∀ n, (a * b).coeff n ≠ 0 → 0 ≤ n := by
    intro n hn
    have := mul_lo la lb n hn
    omega
  have lbc : ∀ n, (b * c).coeff n ≠ 0 → 0 ≤ n := by
    intro n hn
    have := mul_lo lb lc n hn
    omega
  unfold truncMul
  rw [key (a * b) c lab lc, mul_comm a (degTrunc 0 j (b * c)), key (b * c) a lbc la]
  congr 1
  ring

theorem assoc_hi (i : ℤ) (a b c : ℤ[T;T⁻¹]) (ha : InRange i 0 a) (hb : InRange i 0 b)
    (hc : InRange i 0 c) :
    truncMul i 0 (truncMul i 0 a b) c = truncMul i 0 a (truncMul i 0 b c) := by
  have key : ∀ p q : ℤ[T;T⁻¹], (∀ n, p.coeff n ≠ 0 → n ≤ 0) → (∀ n, q.coeff n ≠ 0 → n ≤ 0) →
      degTrunc i 0 (degTrunc i 0 p * q) = degTrunc i 0 (p * q) := by
    intro p q hp hq
    apply lemG
    intro n hn1 hn2
    by_contra hne
    have hhi : ∀ m, (p - degTrunc i 0 p).coeff m ≠ 0 → m ≤ i - 1 := by
      intro m hm
      rw [coeff_sub_trunc] at hm
      by_cases hr : i ≤ m ∧ m ≤ 0
      · rw [if_pos hr] at hm
        exact absurd rfl hm
      · rw [if_neg hr] at hm
        have := hp m hm
        omega
    have := mul_hi hhi hq n hne
    omega
  have la : ∀ n, a.coeff n ≠ 0 → n ≤ 0 := fun n hn => (ha n hn).2
  have lb : ∀ n, b.coeff n ≠ 0 → n ≤ 0 := fun n hn => (hb n hn).2
  have lc : ∀ n, c.coeff n ≠ 0 → n ≤ 0 := fun n hn => (hc n hn).2
  have lab : ∀ n, (a * b).coeff n ≠ 0 → n ≤ 0 := by
    intro n hn
    have := mul_hi la lb n hn
    omega
  have lbc : ∀ n, (b * c).coeff n ≠ 0 → n ≤ 0 := by
    intro n hn
    have := mul_hi lb lc n hn
    omega
  unfold truncMul
  rw [key (a * b) c lab lc, mul_comm a (degTrunc i 0 (b * c)), key (b * c) a lbc la]
  congr 1
  ring

end OMA.P_mo_257458

open LaurentPolynomial OMA.S_mo_257458 OMA.P_mo_257458 in
/-- Truncation is the coefficientwise projection; a unit forces degree 0 into the interval, `(T⁻¹ T) T^j ≠ T⁻¹ (T T^j)` kills `i < 0 < j`, and for one-sided intervals the discarded part of a product stays outside the interval after further multiplication. -/
theorem OMA.solution : type_of% @OMA.S_mo_257458.main := by
  intro i j hij
  constructor
  · rintro ⟨hassoc, u, hu, hunit⟩
    have h0 : i ≤ 0 ∧ 0 ≤ j := by
      by_contra hcon
      have hT := hunit (T i) (inRange_T le_rfl hij)
      have hc := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) hT
      simp only [truncMul] at hc
      rw [coeff_degTrunc, if_pos ⟨le_rfl, hij⟩] at hc
      have hTi : (T i : ℤ[T;T⁻¹]) = AddMonoidAlgebra.single i 1 := rfl
      rw [hTi, AddMonoidAlgebra.coeff_mul_single_apply] at hc
      have hu0 : u.coeff 0 = 0 := by
        by_contra hne
        exact hcon (hu 0 hne)
      simp [hu0] at hc
    have hnot : ¬ (i < 0 ∧ 0 < j) := by
      rintro ⟨hi, hj⟩
      have h := hassoc (T (-1)) (T 1) (T j) (inRange_T (by omega) (by omega))
        (inRange_T (by omega) (by omega)) (inRange_T (by omega) le_rfl)
      have h1 : truncMul i j (T (-1)) (T 1) = 1 := by
        unfold truncMul
        rw [← T_add]
        have h10 : ((-1 : ℤ) + 1) = 0 := by norm_num
        rw [h10]
        exact (degTrunc_of_inRange (inRange_T h0.1 h0.2)).trans T_zero
      have h2 : truncMul i j (T 1) (T j) = 0 := by
        unfold truncMul
        rw [← T_add]
        apply LaurentPolynomial.ext
        intro n
        rw [coeff_degTrunc, T_apply]
        by_cases hr : i ≤ n ∧ n ≤ j
        · rw [if_pos hr, if_neg (by omega)]
          rfl
        · rw [if_neg hr]
          rfl
      rw [h1, h2] at h
      unfold truncMul at h
      rw [one_mul, mul_zero, degTrunc_of_inRange (inRange_T (by omega) le_rfl)] at h
      have hc : (T j : ℤ[T;T⁻¹]).coeff j = (degTrunc i j 0).coeff j := by rw [← h]
      rw [coeff_degTrunc, T_apply] at hc
      simp at hc
    omega
  · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
    · refine ⟨fun a b c ha hb hc => assoc_lo j a b c ha hb hc, 1, ?_, ?_⟩
      · rw [← T_zero]
        exact inRange_T le_rfl hj
      · intro a ha
        unfold truncMul
        rw [one_mul]
        exact degTrunc_of_inRange ha
    · refine ⟨fun a b c ha hb hc => assoc_hi i a b c ha hb hc, 1, ?_, ?_⟩
      · rw [← T_zero]
        exact inRange_T hi le_rfl
      · intro a ha
        unfold truncMul
        rw [one_mul]
        exact degTrunc_of_inRange ha
