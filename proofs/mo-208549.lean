import OMAStatements.S_mo_208549
import Mathlib

namespace OMA.P_mo_208549

lemma arch_sum {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → L) (B : ℝ) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    calc v (f a + ∑ i ∈ s, f i) ≤ v (f a) + v (∑ i ∈ s, f i) := v.add_le _ _
      _ ≤ B + s.card * B := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : ℝ) * B := by push_cast; ring

lemma um_sum {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hv : ∀ x y : L, v (x + y) ≤ max (v x) (v y)) {ι : Type*} (s : Finset ι)
    (f : ι → L) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma nL (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K] [FiniteDimensional K L] :
    (Module.finrank K L : L) ≠ 0 := by
  rw [← map_natCast (algebraMap K L)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')

lemma diff (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] [IsGalois K L] (x : L) :
    x - algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) =
      (Module.finrank K L : L)⁻¹ * ∑ σ : L ≃ₐ[K] L, (x - σ x) := by
  have hn := nL K L
  rw [map_mul, map_inv₀, map_natCast, trace_eq_sum_automorphisms, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul]
  field_simp

end OMA.P_mo_208549

open OMA.P_mo_208549 in
/-- Galois averaging (trace / degree) gives the approximants; Krasner and rationality via the
Galois correspondence; explicit scaled sqrt 2 for the quadratic part. -/
theorem OMA.solution : type_of% @OMA.S_mo_208549.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ _ n p
    set d := Module.finrank K L with hd
    have hn : (d : L) ≠ 0 := nL K L
    have hdpos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have hcard : (Finset.univ : Finset (L ≃ₐ[K] L)).card = d := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    refine ⟨fun j => (d : K)⁻¹ * Algebra.trace K L (p j), ?_, ?_, ?_⟩
    · intro v ε hv hσ j
      rw [diff, map_mul, map_inv₀, hv]
      have := arch_sum v Finset.univ (fun σ : L ≃ₐ[K] L => p j - σ (p j)) ε
        (fun σ _ => by rw [AbsoluteValue.map_sub]; exact hσ σ j)
      rw [hcard] at this
      calc (d : ℝ)⁻¹ * v (∑ σ : L ≃ₐ[K] L, (p j - σ (p j))) ≤ (d : ℝ)⁻¹ * (d * ε) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε := by field_simp
    · intro v hum hv1
      have hinv : v (d : L)⁻¹ = 1 := by rw [map_inv₀, hv1, inv_one]
      refine ⟨?_, ?_⟩
      · intro ε hε hσ j
        rw [diff, map_mul, hinv, one_mul]
        exact um_sum v hum _ _ ε hε fun σ _ => by rw [AbsoluteValue.map_sub]; exact hσ σ j
      · intro hinvar r j
        rw [diff, map_mul, hinv, one_mul]
        refine um_sum v hum _ _ _ (v.nonneg _) fun σ _ => ?_
        have e : p j - σ (p j) = (p j - algebraMap K L (r j)) + σ (algebraMap K L (r j) - p j) := by
          rw [map_sub, AlgEquiv.commutes]; ring
        rw [e]
        refine (hum _ _).trans (max_le le_rfl ?_)
        rw [hinvar, AbsoluteValue.map_sub]
    · intro v r ε hinvar hr
      have key : ∀ (σ : L ≃ₐ[K] L) (j : Fin n), σ (p j) - p j =
          σ (p j - algebraMap K L (r j)) + (algebraMap K L (r j) - p j) := by
        intro σ j; rw [map_sub, AlgEquiv.commutes]; ring
      refine ⟨fun σ j => ?_, fun hum σ j => ?_⟩
      · rw [key]
        refine (v.add_le _ _).trans ?_
        rw [hinvar, AbsoluteValue.map_sub v (algebraMap K L (r j))]
        linarith [hr j]
      · rw [key]
        refine (hum _ _).trans (max_le ?_ ?_)
        · rw [hinvar]; exact hr j
        · rw [AbsoluteValue.map_sub]; exact hr j
  · intro K L _ _ _ _ _ v hum hinvar x y h
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({y} : Set L)),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hy : σ y = y := hσ ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
    by_contra hne
    have h1 := h σ hne
    have e : σ x - x = σ (x - y) + (y - x) := by rw [map_sub, hy]; ring
    have h2 : v (σ x - x) ≤ v (y - x) := by
      rw [e]
      refine (hum _ _).trans (max_le ?_ le_rfl)
      rw [hinvar, AbsoluteValue.map_sub]
    linarith
  · intro K L _ _ _ _ _ v x
    constructor
    · rintro ⟨a, rfl⟩ ε hε σ
      simp [hε]
    · intro h
      have hfix : ∀ σ : L ≃ₐ[K] L, σ x = x := by
        intro σ
        by_contra hne
        have hpos : 0 < v (σ x - x) := v.pos (sub_ne_zero.mpr hne)
        exact lt_irrefl _ (h _ hpos σ)
      have := (IsGalois.mem_bot_iff_fixed x).mpr hfix
      exact IntermediateField.mem_bot.mp this
  · intro S hS N ε hε
    set Q : ℕ := ∏ q ∈ S, q with hQ
    have hQpos : 0 < Q := Finset.prod_pos fun q hq => (hS q hq).pos
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * (Q : ℝ) ^ N / ε)
    set B : ℕ := m * Q + 1 with hB
    have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    have hBpos : (0 : ℝ) < B := by positivity
    have hBm : (m : ℝ) < B := by
      rw [hB]; push_cast
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
      nlinarith
    set α : ℝ := √2 * (((Q : ℚ) ^ N / B : ℚ) : ℝ) with hα
    have hqne : ((Q : ℚ) ^ N / B : ℚ) ≠ 0 := by
      have : (0 : ℚ) < B := by exact_mod_cast hBpos
      positivity
    refine ⟨α, 2 * (Q : ℚ) ^ (2 * N) / B ^ 2, ?_, ?_, ?_, ?_⟩
    · rw [hα, mul_pow, Real.sq_sqrt (by norm_num)]
      push_cast; ring
    · intro r hr
      exact (irrational_sqrt_two.mul_ratCast hqne) ⟨r, hr⟩
    · have hα0 : 0 ≤ α := by
        rw [hα]; push_cast; positivity
      have e : (-α) - α = -(2 * α) := by ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      have hs : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1 : 2 * α < 4 * (Q : ℝ) ^ N / B := by
        rw [hα, lt_div_iff₀ hBpos]; push_cast
        rw [show 2 * (√2 * ((Q : ℝ) ^ N / B)) * B = 2 * √2 * (Q : ℝ) ^ N by field_simp]
        have : (0 : ℝ) < (Q : ℝ) ^ N := by positivity
        nlinarith
      have h2 : 4 * (Q : ℝ) ^ N / B < 4 * (Q : ℝ) ^ N / m :=
        div_lt_div_of_pos_left (by positivity) hmpos hBm
      have h3 : 4 * (Q : ℝ) ^ N / m < ε := by
        rw [div_lt_iff₀ hmpos]; rw [div_lt_iff₀ hε] at hm; linarith
      linarith
    · intro q hq
      have hqQ : q ∣ Q := Finset.dvd_prod_of_mem _ hq
      refine ⟨8 * (Q : ℤ) ^ (2 * N), (B : ℤ) ^ 2, by positivity, ?_, ?_, ?_⟩
      · push_cast; ring
      · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (by exact_mod_cast hqQ) _) _
      · intro hdiv
        have h1 : q ∣ B ^ 2 := by exact_mod_cast hdiv
        have h2 : q ∣ B := (hS q hq).dvd_of_dvd_pow h1
        have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqQ m)).mp h2
        exact (hS q hq).one_lt.ne' (Nat.dvd_one.mp h3)
