import OMAStatements.S_mo_88084
import Mathlib

namespace OMA.P88084
open OMA.S_mo_88084 Finset PowerSeries

lemma finSum_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) : ∀ n, finSum f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [finSum, finSum_eq f n, sum_range_succ]

lemma fact_eq : ∀ n, fact n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [fact, fact_eq n, Nat.factorial_succ]

lemma fps_eq {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    fpsMul f g n = coeff n (mk f * mk g) := by
  rw [fpsMul, finSum_eq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk f) * coeff j (mk g))]
  simp [coeff_mk]

noncomputable def G (n : ℕ) : ℚ := bernoulli' n / (n.factorial : ℚ)

lemma G_rec (n : ℕ) : fpsMul G toddDenom n = expSeries n := by
  rw [fpsMul, finSum_eq]
  simp only [G, toddDenom, expSeries, fact_eq]
  have h := sum_bernoulli' (n + 1)
  have hf : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have key : ∀ k ∈ range (n + 1), bernoulli' k / (k.factorial : ℚ) * (1 / ((n - k + 1).factorial : ℚ))
      = ((n + 1).choose k : ℚ) * bernoulli' k / ((n + 1).factorial : ℚ) := by
    intro k hk
    rw [mem_range] at hk
    rw [Nat.cast_choose ℚ (by omega : k ≤ n + 1)]
    have e : n + 1 - k = n - k + 1 := by omega
    rw [e]
    have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : ((n - k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    first | (field_simp; done) | (field_simp; ring)
  rw [sum_congr rfl key, ← sum_div]
  have h' : ∑ k ∈ range (n + 1), ((n + 1).choose k : ℚ) * bernoulli' k = ((n + 1 : ℕ) : ℚ) := h
  rw [h', Nat.factorial_succ]
  have h3 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  first | (field_simp; done) | (field_simp; ring)

lemma F_eq (F : ℕ → ℚ) (hF : ∀ n, fpsMul F toddDenom n = expSeries n) : ∀ n, F n = G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hF n
    rw [← G_rec n, fpsMul, fpsMul, finSum_eq, finSum_eq, sum_range_succ, sum_range_succ] at h1
    have e : ∑ x ∈ range n, F x * toddDenom (n - x) = ∑ x ∈ range n, G x * toddDenom (n - x) :=
      sum_congr rfl (fun x hx => by rw [ih x (mem_range.mp hx)])
    rw [e, Nat.sub_self] at h1
    simpa [toddDenom, fact_eq] using h1

variable {R : Type*} [CommRing R]

noncomputable def Dd (A : R⟦X⟧) : R⟦X⟧ := mk (fun n => (n : R) * coeff n A)

lemma coeff_Dd (A : R⟦X⟧) (n : ℕ) : coeff n (Dd A) = n * coeff n A := coeff_mk _ _

lemma Dd_mul (A B : R⟦X⟧) : Dd (A * B) = Dd A * B + A * Dd B := by
  ext n
  simp only [coeff_Dd, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]; push_cast; ring

lemma Dd_rescale (a : R) (A : R⟦X⟧) : Dd (rescale a A) = rescale a (Dd A) := by
  ext n; simp only [coeff_Dd, coeff_rescale]; ring

lemma mumford_eq (lam : ℕ → R) (k : ℕ) :
    mumfordRel lam k = ∑ i ∈ range (k + 1), (-1 : R) ^ i * lam i * lam (k - i) := by
  rw [mumfordRel, fpsMul, finSum_eq]; rfl

lemma mumford0 (lam : ℕ → R) (h0 : lam 0 = 1) : mumfordRel lam 0 = 1 := by
  rw [mumford_eq]; simp [h0]

lemma mumford2 (lam : ℕ → R) (h0 : lam 0 = 1) : mumfordRel lam 2 = 2 * lam 2 - lam 1 ^ 2 := by
  rw [mumford_eq]; simp [sum_range_succ, h0]; ring

lemma key_ideal (lam : ℕ → R) (hM : ∀ m : ℕ, 1 ≤ m → mumfordRel lam (2 * m) = 0)
    (I : Ideal R) (k : ℕ) (hk : 1 ≤ k) (hI : ∀ j, k < j → lam j ∈ I) : lam k * lam k ∈ I := by
  have h := hM k hk
  rw [mumford_eq, ← add_sum_erase (range (2 * k + 1)) (fun i => (-1 : R) ^ i * lam i * lam (2 * k - i))
    (mem_range.mpr (by omega : k < 2 * k + 1))] at h
  beta_reduce at h
  have hrest : ∑ x ∈ (range (2 * k + 1)).erase k, (-1 : R) ^ x * lam x * lam (2 * k - x) ∈ I := by
    apply Ideal.sum_mem
    intro i hi
    rw [mem_erase, mem_range] at hi
    rcases Nat.lt_or_gt_of_ne hi.1 with h1 | h1
    · exact Ideal.mul_mem_left _ _ (hI (2 * k - i) (by omega))
    · rw [mul_assoc, mul_comm (lam i), ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (hI _ h1)
  have hk' : (-1 : R) ^ k * lam k * lam (2 * k - k) ∈ I := by
    have : (-1 : R) ^ k * lam k * lam (2 * k - k) =
        -∑ x ∈ (range (2 * k + 1)).erase k, (-1 : R) ^ x * lam x * lam (2 * k - x) := by
      linear_combination h
    rw [this]; exact I.neg_mem hrest
  have e : 2 * k - k = k := by omega
  rw [e] at hk'
  have : lam k * lam k = (-1 : R) ^ k * ((-1 : R) ^ k * lam k * lam k) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [this]; exact Ideal.mul_mem_left _ _ hk'


lemma odd_mono {lam : ℕ → R} {half : R} {b b' : ℕ} (hb : b ≤ b') {x : R}
    (h : InOddGen lam half b x) : InOddGen lam half b' x := by
  induction h with
  | of_zero => exact InOddGen.of_zero
  | of_one => exact InOddGen.of_one
  | of_half => exact InOddGen.of_half
  | of_odd j hj => exact InOddGen.of_odd j (by omega)
  | neg _ ih => exact InOddGen.neg ih
  | add _ _ ih1 ih2 => exact InOddGen.add ih1 ih2
  | mul _ _ ih1 ih2 => exact InOddGen.mul ih1 ih2

lemma odd_sum {lam : ℕ → R} {half : R} {b : ℕ} (f : ℕ → R) :
    ∀ n, (∀ i < n, InOddGen lam half b (f i)) → InOddGen lam half b (∑ i ∈ range n, f i)
  | 0, _ => by simpa using InOddGen.of_zero
  | n + 1, h => by
    rw [sum_range_succ]
    exact InOddGen.add (odd_sum f n (fun i hi => h i (by omega))) (h n (by omega))

lemma odd_negpow {lam : ℕ → R} {half : R} {b : ℕ} : ∀ i, InOddGen lam half b ((-1 : R) ^ i)
  | 0 => by simpa using InOddGen.of_one
  | i + 1 => by rw [pow_succ]; exact InOddGen.mul (odd_negpow i) (InOddGen.neg InOddGen.of_one)

end OMA.P88084

open OMA.S_mo_88084 OMA.P88084 Finset PowerSeries in
/-- Todd coefficients are bernoulli'/n! (odd ones vanish); Mumford relations via the derivation
x d/dx on power series and c(-x)c(x); generation by strong induction; nilpotency via primes. -/
theorem OMA.solution : type_of% @OMA.S_mo_88084.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF
    have hG := F_eq F hF
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hG]; norm_num [G]
    · rw [hG]; norm_num [G]
    · rw [hG]; norm_num [G, Nat.factorial]
    · rw [hG]; norm_num [G]
    · intro m hm
      rw [hG, G, bernoulli'_eq_zero_of_odd ⟨m, rfl⟩ (by omega), zero_div]
  · intro R _ lam p htor h0 hN
    set L : R⟦X⟧ := mk lam with hL
    set Q : R⟦X⟧ := mk (newtonCoeff p) with hQ
    have hDL : Dd L = L * Q := by
      ext k; rw [coeff_Dd, hL, coeff_mk, hN k, fps_eq]
    have hAlt : mk (altSeries lam) = rescale (-1 : R) L := by
      rw [hL, rescale_mk]; rfl
    have hM : ∀ k, mumfordRel lam k = coeff k (rescale (-1 : R) L * L) := by
      intro k; rw [mumfordRel, fps_eq, hAlt]
    set M := rescale (-1 : R) L * L with hMdef
    have hmkM : mk (mumfordRel lam) = M := by ext k; rw [coeff_mk, hM]
    have hE : rescale (-1 : R) Q + Q = mk (evenNegTwo p) := by
      ext n
      rw [map_add, coeff_rescale, hQ, coeff_mk, coeff_mk]
      rcases n with _ | k
      · simp [newtonCoeff, evenNegTwo]
      · rcases Nat.even_or_odd k with hk | hk
        · have h1 : (k + 1) % 2 = 1 := by rcases hk with ⟨j, rfl⟩; omega
          simp [newtonCoeff, evenNegTwo, h1, hk.neg_one_pow, pow_succ]
        · have h1 : (k + 1) % 2 = 0 := by rcases hk with ⟨j, rfl⟩; omega
          simp [newtonCoeff, evenNegTwo, h1, hk.neg_one_pow, pow_succ]; ring
    have hDM : Dd M = M * mk (evenNegTwo p) := by
      rw [hMdef, Dd_mul, Dd_rescale, hDL, map_mul, ← hE]; ring
    have hrM : rescale (-1 : R) M = M := by
      rw [hMdef, map_mul, rescale_rescale, show ((-1 : R) * -1) = 1 by ring, rescale_one,
        RingHom.id_apply, mul_comm]
    have hodd : ∀ m : ℕ, mumfordRel lam (2 * m + 1) = 0 := by
      intro m
      have h := congrArg (coeff (2 * m + 1)) hrM
      rw [coeff_rescale, Odd.neg_one_pow ⟨m, rfl⟩, ← hM] at h
      apply htor 2 (by norm_num)
      push_cast; linear_combination -h
    have hb : ∀ k : ℕ, (k : R) * mumfordRel lam k = fpsMul (mumfordRel lam) (evenNegTwo p) k := by
      intro k; rw [fps_eq, hmkM, ← hDM, coeff_Dd, hM]
    have hc : (∀ m : ℕ, 1 ≤ m → p (2 * m) = 0) ↔ (∀ k : ℕ, 1 ≤ k → mumfordRel lam k = 0) := by
      constructor
      · intro hp k hk
        have hE0 : mk (evenNegTwo p) = 0 := by
          ext n; rw [coeff_mk, map_zero]; unfold evenNegTwo
          split_ifs with h1 h2
          · rfl
          · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
            rw [hp m (by omega), mul_zero]
          · rfl
        apply htor k (by omega)
        rw [hb, fps_eq, hE0, mul_zero, map_zero]
      · intro hk m hm
        have h1 : mk (mumfordRel lam) = 1 := by
          ext n; rw [coeff_mk, coeff_one]
          split_ifs with hn
          · subst hn; exact mumford0 lam h0
          · exact hk n (by omega)
        have h2 := hb (2 * m)
        rw [fps_eq, h1, one_mul, coeff_mk, hk (2 * m) (by omega), mul_zero] at h2
        unfold evenNegTwo at h2
        rw [if_neg (by omega), if_pos (by omega)] at h2
        apply htor 2 (by norm_num)
        push_cast; linear_combination h2
    refine ⟨hodd, hb, hc, ?_⟩
    rw [hc]
    constructor
    · intro h m hm; exact h _ (by omega)
    · intro h k hk
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, ← two_mul]; exact h m (by omega)
      · rw [hm]; exact hodd m
  · intro R _ lam half hhalf h0 hM
    have e2 := mumford2 lam h0
    have h2 : mumfordRel lam 2 = 0 := hM 1 le_rfl
    have e4 : mumfordRel lam 4 = 2 * lam 4 - 2 * lam 1 * lam 3 + lam 2 ^ 2 := by
      rw [mumford_eq]; simp [sum_range_succ, h0]; ring
    have h4 : mumfordRel lam 4 = 0 := hM 2 (by norm_num)
    have e6 : mumfordRel lam 6 =
        2 * lam 6 - 2 * lam 1 * lam 5 + 2 * lam 2 * lam 4 - lam 3 ^ 2 := by
      rw [mumford_eq]; simp [sum_range_succ, h0]; ring
    have h6 : mumfordRel lam 6 = 0 := hM 3 (by norm_num)
    rw [e2] at h2; rw [e4] at h4; rw [e6] at h6
    refine ⟨by linear_combination -h2, by linear_combination h4,
      by linear_combination 4 * h4 - (lam 1 ^ 2 + 2 * lam 2) * h2, by linear_combination -h6, ?_⟩
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨j, hj⟩
      · rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · have : k = 0 := by omega
          subst this; rw [h0]; exact InOddGen.of_one
        · obtain ⟨n', hn'⟩ : ∃ n', k = n' + 2 := ⟨k - 2, by omega⟩
          have hMk : mumfordRel lam k = 0 := by
            rw [show k = 2 * m by omega]; exact hM m hm0
          rw [mumford_eq, hn', sum_range_succ, sum_range_succ'] at hMk
          have hev : Even (n' + 2) := ⟨m, by omega⟩
          rw [Nat.sub_self, Nat.sub_zero, h0, hev.neg_one_pow] at hMk
          simp only [pow_zero, one_mul, mul_one] at hMk
          set S := ∑ i ∈ range (n' + 1), (-1 : R) ^ (i + 1) * lam (i + 1) * lam (n' + 2 - (i + 1))
            with hS
          have hl : lam (n' + 2) = -(half * S) := by
            linear_combination half * hMk - lam (n' + 2) * hhalf
          rw [hn', hl]
          refine InOddGen.neg (InOddGen.mul InOddGen.of_half ?_)
          apply odd_sum
          intro i hi
          refine InOddGen.mul (InOddGen.mul (odd_negpow _) ?_) ?_
          · exact odd_mono (by omega) (ih (i + 1) (by omega))
          · exact odd_mono (by omega) (ih (n' + 2 - (i + 1)) (by omega))
      · rw [hj]; exact InOddGen.of_odd j le_rfl
  · intro R _ g lam h0 hM hcut
    have hsq : 1 ≤ g → lam g ^ 2 = 0 := by
      intro hg
      have := key_ideal lam hM ⊥ g hg (fun j hj => by rw [hcut j hj]; exact Ideal.zero_mem _)
      rw [Ideal.mem_bot] at this; rw [pow_two]; exact this
    refine ⟨hsq, ?_, ?_, ?_⟩
    · intro hg; subst hg; exact hsq le_rfl
    · intro hg; subst hg
      have hs := hsq (by norm_num)
      refine ⟨hs, ?_⟩
      have h2 : mumfordRel lam 2 = 0 := hM 1 le_rfl
      rw [mumford2 lam h0] at h2
      linear_combination (-(lam 1 ^ 2 + 2 * lam 2)) * h2 + 4 * hs
    · intro k hk
      have hn : IsNilpotent (lam k) := by
        rw [nilpotent_iff_mem_prime]
        intro P hP
        have claim : ∀ d k, g < k + d → 1 ≤ k → lam k ∈ P := by
          intro d
          induction d with
          | zero => intro k hk _; rw [hcut k (by omega)]; exact P.zero_mem
          | succ d ihd =>
            intro k hkd hk1
            by_cases hgk : g < k
            · rw [hcut k hgk]; exact P.zero_mem
            · have := key_ideal lam hM P k hk1 (fun j hj => ihd j (by omega) (by omega))
              rcases hP.mem_or_mem this with h | h <;> exact h
        exact claim (g + 1) k (by omega) hk
      exact hn
