import OMAStatements.S_mo_512004
import Mathlib

namespace OMA.S_mo_512004.Pf
open OMA.S_mo_512004 PowerSeries

noncomputable def T (f : FPS2) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => f (i, j)

lemma coeffT (f : FPS2) (i j : ℕ) : coeff j (coeff i (T f)) = f (i, j) := by
  simp [T, coeff_mk]

lemma mulT (f g : FPS2) (p : ℕ × ℕ) :
    fpsMul f g p = coeff p.2 (coeff p.1 (T f * T g)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  unfold fpsMul
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro b _
  simp [coeffT]

lemma T_mul (f g : FPS2) : T (fpsMul f g) = T f * T g := by
  ext i j; rw [coeffT, mulT]

lemma T_inj {f g : FPS2} (h : T f = T g) : f = g := by
  funext p
  have := congrArg (fun F => coeff p.2 (coeff p.1 F)) h
  simpa [coeffT] using this

lemma T_add (f g : FPS2) : T (fpsAdd f g) = T f + T g := by
  ext i j; simp [coeffT, fpsAdd]

lemma T_one : T fpsOne = 1 := by
  ext i j
  rw [coeffT]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [fpsOne, coeff_one, hi, hj]

lemma T_monom (a b : ℕ) : T (fpsMonom a b) = monomial a (monomial b (1 : ℚ)) := by
  ext i j
  rw [coeffT]
  simp only [fpsMonom, coeff_monomial]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj, coeff_monomial]

lemma mono_eq (a : ℕ) (M : PowerSeries ℚ) : monomial a M = X ^ a * C M := by
  ext n
  rw [coeff_X_pow_mul', coeff_monomial]
  by_cases h : n = a
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h2
    · rw [coeff_C, if_neg (by omega)]
    · rfl

lemma monom_mul (a b c d : ℕ) :
    fpsMul (fpsMonom a b) (fpsMonom c d) = fpsMonom (a + c) (b + d) := by
  apply T_inj
  rw [T_mul, T_monom, T_monom, T_monom, monomial_mul_monomial, monomial_mul_monomial, mul_one]

lemma monom_mul_left (a b : ℕ) (h : FPS2) (p : ℕ × ℕ) :
    fpsMul (fpsMonom a b) h p = if a ≤ p.1 ∧ b ≤ p.2 then h (p.1 - a, p.2 - b) else 0 := by
  rw [mulT, T_monom, mono_eq a, mul_assoc, coeff_X_pow_mul']
  by_cases h1 : a ≤ p.1
  · rw [if_pos h1, coeff_C_mul, ← X_pow_eq, coeff_X_pow_mul']
    by_cases h2 : b ≤ p.2
    · rw [if_pos h2, if_pos ⟨h1, h2⟩, coeffT]
    · rw [if_neg h2, if_neg (fun hh => h2 hh.2)]
  · rw [if_neg h1, if_neg (fun hh => h1 hh.1)]; simp

lemma low_mul (n : ℕ) (g h : FPS2) (hg : InMaxIdeal n g) (hh : InMaxIdeal n h)
    (i j : ℕ) (hij : i + j < 2 * n) : fpsMul g h (i, j) = 0 := by
  unfold fpsMul
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  simp only at ha hb ⊢
  rw [Finset.mem_range] at ha hb
  by_cases h1 : g (a, b) = 0
  · simp [h1]
  by_cases h2 : h (i - a, j - b) = 0
  · simp [h2]
  exfalso
  have d1 : n ∣ a + b := by
    by_contra hc; exact h1 (hg.1 a b hc)
  have d2 : n ∣ (i - a) + (j - b) := by
    by_contra hc; exact h2 (hh.1 _ _ hc)
  have n1 : a + b ≠ 0 := by
    intro hz
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; exact h1 hg.2
  have n2 : (i - a) + (j - b) ≠ 0 := by
    intro hz
    have ha0 : i - a = 0 := by omega
    have hb0 : j - b = 0 := by omega
    rw [ha0, hb0] at h2; exact h2 hh.2
  have l1 := Nat.le_of_dvd (Nat.pos_of_ne_zero n1) d1
  have l2 := Nat.le_of_dvd (Nat.pos_of_ne_zero n2) d2
  omega

lemma mem_u (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) (hab : a + b = n) : InMaxIdeal n (fpsMonom a b) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    simp only [fpsMonom]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by rw [hab])
  · simp only [fpsMonom]
    rw [if_neg]
    omega

lemma decomp (n : ℕ) (hn : 1 ≤ n) (f : FPS2) (hf : InVeroneseRing n f)
    (hlow : ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) :
    ∃ h0 hn' : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn' ∧
      f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn') := by
  refine ⟨fun q => f (q.1 + n, q.2), fun q => if q.1 < n then f (q.1, q.2 + n) else 0,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    apply hf
    intro hd; apply h
    have : n ∣ i + n + j - n := Nat.dvd_sub hd (dvd_refl n)
    have e : i + n + j - n = i + j := by omega
    rwa [e] at this
  · exact hlow _ _ (by simp; omega)
  · intro i j h
    show (if i < n then f (i, j + n) else 0) = 0
    split_ifs
    · apply hf
      intro hd; apply h
      have : n ∣ i + (j + n) - n := Nat.dvd_sub hd (dvd_refl n)
      have e : i + (j + n) - n = i + j := by omega
      rwa [e] at this
    · rfl
  · show (if 0 < n then f (0, 0 + n) else 0) = 0
    rw [if_pos (by omega)]
    exact hlow _ _ (by omega)
  · funext ⟨i, j⟩
    simp only [fpsAdd, veroneseGen, monom_mul_left, Nat.sub_zero, Nat.sub_self]
    by_cases h1 : n ≤ i
    · rw [if_pos ⟨h1, Nat.zero_le _⟩]
      have : ¬ (i < n) := by omega
      simp only [this, if_false, ite_self, add_zero]
      congr 1; ext <;> simp; omega
    · rw [if_neg (fun hh => h1 hh.1), zero_add]
      by_cases h2 : n ≤ j
      · rw [if_pos ⟨Nat.zero_le _, h2⟩]
        rw [if_pos (by omega : i < n)]
        congr 1; ext <;> simp; omega
      · rw [if_neg (fun hh => h2 hh.2)]
        exact hlow _ _ (by omega)

end OMA.S_mo_512004.Pf

open OMA.S_mo_512004 OMA.S_mo_512004.Pf in
/-- Identify FPS2 with ℚ⟦X⟧⟦X⟧ for the ring axioms; monomial multiplication rules; a degree
count shows products of two elements of m_n vanish below degree 2n, and the converse is the explicit
decomposition f = t₁ⁿ h₀ + t₂ⁿ hₙ. -/
theorem OMA.solution : type_of% @OMA.S_mo_512004.main := by
  have P3 : ∀ n r s r' s' : ℕ, r ≤ n → s ≤ n → r' ≤ n → s' ≤ n → r + s = r' + s' →
      fpsMul (veroneseGen n r) (veroneseGen n s) =
        fpsMul (veroneseGen n r') (veroneseGen n s') := by
    intro n r s r' s' hr hs hr' hs' hsum
    simp only [veroneseGen, monom_mul]
    congr 1 <;> omega
  have P4 : ∀ n : ℕ, 1 ≤ n → ∀ f : FPS2, InVeroneseRing n f →
      (InMaxIdealSq n f ↔ ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) ∧
      ((∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) →
        ∃ h0 hn : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn ∧
          f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn)) := by
    intro n hn f hf
    refine ⟨⟨?_, ?_⟩, decomp n hn f hf⟩
    · rintro ⟨k, g, h, hg, hh, rfl⟩ i j hij
      apply Finset.sum_eq_zero
      intro idx _
      exact low_mul n _ _ (hg idx) (hh idx) i j hij
    · intro hlow
      obtain ⟨h0, hn', m0, mn, hfe⟩ := decomp n hn f hf hlow
      refine ⟨2, ![veroneseGen n 0, veroneseGen n n], ![h0, hn'], ?_, ?_, ?_⟩
      · intro idx
        fin_cases idx
        · exact mem_u n hn (n - 0) 0 (by omega)
        · exact mem_u n hn (n - n) n (by omega)
      · intro idx
        fin_cases idx
        · exact m0
        · exact mn
      · funext p
        rw [hfe]
        simp [Fin.sum_univ_two, fpsAdd]
  refine ⟨?_, ?_, P3, P3 2 0 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl,
    P4, ?_, ?_⟩
  · intro n hn
    have hnp : 0 < n := hn
    refine ⟨?_, ?_, ?_⟩
    · intro m a h
      simp only [chartToExp, expToChart]
      rw [Nat.sub_add_cancel h]
      exact ⟨dvd_mul_left n m, by rw [Nat.mul_div_cancel m hnp]⟩
    · intro i j hd
      simp only [chartToExp, expToChart]
      rw [Nat.div_mul_cancel hd]
      refine ⟨by omega, ?_⟩
      ext <;> simp
    · intro m
      refine ⟨fun r => by have := r.isLt; omega, ?_⟩
      intro i j hij
      refine ⟨⟨j, by omega⟩, ⟨by simp; omega, rfl⟩, ?_⟩
      rintro r ⟨_, h2⟩
      exact Fin.ext h2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g h; apply T_inj; rw [T_mul, T_mul, T_mul, T_mul, mul_assoc]
    · intro f g; apply T_inj; rw [T_mul, T_mul, mul_comm]
    · intro f; apply T_inj; rw [T_mul, T_one, one_mul]
    · intro f g h; apply T_inj; rw [T_mul, T_add, T_add, T_mul, T_mul, mul_add]
    · intro n
      refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
      · intro i j h
        simp only [fpsOne]
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact h (dvd_zero n)
      · intro f g hf hg
        refine ⟨?_, ?_, ?_⟩
        · intro i j h; simp [fpsAdd, hf i j h, hg i j h]
        · intro i j h; simp [fpsNeg, hf i j h]
        · intro i j h
          unfold fpsMul
          apply Finset.sum_eq_zero
          intro a ha
          apply Finset.sum_eq_zero
          intro b hb
          simp only at ha hb ⊢
          rw [Finset.mem_range] at ha hb
          by_cases hd : n ∣ a + b
          · have : ¬ n ∣ (i - a) + (j - b) := by
              intro h2; apply h
              have := Nat.dvd_add hd h2
              have e : a + b + (i - a + (j - b)) = i + j := by omega
              rwa [e] at this
            rw [hg _ _ this, mul_zero]
          · rw [hf _ _ hd, zero_mul]
    · intro f i j h
      exact absurd (one_dvd _) h
  · intro n hn
    refine ⟨fun f g => rfl, fun c f => rfl, ?_, ?_, by omega⟩
    · intro v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j h
        apply Finset.sum_eq_zero
        intro r _
        simp only [fpsSmul, veroneseGen, fpsMonom]
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2⟩
        apply h
        have := r.isLt
        have e : i + j = n := by omega
        rw [e]
      · apply Finset.sum_eq_zero
        intro r _
        simp only [fpsSmul, veroneseGen, fpsMonom]
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2⟩
        have := r.isLt
        omega
      · funext r
        unfold degNMap degNSection
        rw [Finset.sum_eq_single r]
        · simp [fpsSmul, veroneseGen, fpsMonom]
        · intro b _ hb
          simp only [fpsSmul, veroneseGen, fpsMonom]
          rw [if_neg, mul_zero]
          rintro ⟨_, h2⟩
          exact hb (Fin.ext h2.symm)
        · simp
    · intro f hf
      rw [(P4 n hn f hf.1).1]
      constructor
      · intro h0 i j hij
        by_cases hd : n ∣ i + j
        · obtain ⟨k, hk⟩ := hd
          rcases k with _ | _ | k
          · have hi : i = 0 := by simp at hk; omega
            have hj : j = 0 := by simp at hk; omega
            subst hi; subst hj; exact hf.2
          · have hj : j < n + 1 := by simp at hk; omega
            have := congrFun h0 ⟨j, hj⟩
            simp only [degNMap] at this
            have e : n - j = i := by simp at hk; omega
            rw [e] at this
            exact this
          · exfalso
            have : n * (k + 1 + 1) ≥ 2 * n := by nlinarith
            omega
        · exact hf.1 i j hd
      · intro hlow
        funext r
        simp only [degNMap]
        apply hlow
        have := r.isLt
        omega
  · intro n k hn hk
    exact ⟨by nlinarith, Nat.zero_le _⟩
