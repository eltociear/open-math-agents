import OMAStatements.S_mo_445241

namespace OMA.P_mo_445241
open OMA.S_mo_445241 Filter
open scoped Topology

lemma sep_iff (t₀ : ℝ) : ∀ (n : ℕ) (f : ℝ → ℝ), AnalyticAt ℝ f t₀ →
    (SeparatesAfter t₀ n f ↔ analyticOrderAt f t₀ = n) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    simp only [SeparatesAfter, Nat.cast_zero, analyticOrderAt_eq_zero]
    tauto
  | succ n ih =>
    intro f hf
    simp only [SeparatesAfter]
    rw [hf.analyticOrderAt_eq_natCast]
    constructor
    · rintro ⟨g, hg, hfg, hsep⟩
      obtain ⟨g1, hg1, hg10, hev⟩ := hg.analyticOrderAt_eq_natCast.mp ((ih g hg).mp hsep)
      refine ⟨g1, hg1, hg10, (hfg.and hev).mono fun t ht => ?_⟩
      rw [ht.1, ht.2, smul_eq_mul, smul_eq_mul, pow_succ]
      ring
    · rintro ⟨g1, hg1, hg10, hev⟩
      have hga : AnalyticAt ℝ (fun t => (t - t₀) ^ n * g1 t) t₀ :=
        ((analyticAt_id.sub analyticAt_const).pow n).mul hg1
      refine ⟨fun t => (t - t₀) ^ n * g1 t, hga, hev.mono fun t ht => ?_, ?_⟩
      · rw [ht, smul_eq_mul, pow_succ]
        ring
      · rw [ih _ hga, hga.analyticOrderAt_eq_natCast]
        exact ⟨g1, hg1, hg10, Eventually.of_forall fun t => by simp [smul_eq_mul]⟩

lemma contact_iff (f : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) (hf : AnalyticAt ℝ f t₀) :
    HasContactOrder f t₀ k ↔ analyticOrderAt f t₀ = k := by
  have e1 := natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k) hf
  have e2 := natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k + 1) hf
  unfold HasContactOrder
  constructor
  · rintro ⟨h1, h2⟩
    have hle := e1.mpr h1
    have hnot : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f t₀ := by
      intro h
      exact h2 (e2.mp h k (Nat.lt_succ_self k))
    by_cases htop : analyticOrderAt f t₀ = ⊤
    · exact absurd (htop ▸ le_top) hnot
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hm] at hle hnot ⊢
      rw [Nat.cast_le] at hle hnot
      rw [Nat.cast_inj]
      omega
  · intro ho
    refine ⟨e1.mp (le_of_eq ho.symm), fun h => ?_⟩
    have : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f t₀ := by
      apply e2.mpr
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact e1.mp (le_of_eq ho.symm) i hi
      · exact h
    rw [ho, Nat.cast_le] at this
    omega

end OMA.P_mo_445241

open OMA.S_mo_445241 OMA.P_mo_445241 in
/-- Both conditions say that the analytic order of the pulled-back equation is exactly k. -/
theorem OMA.solution : type_of% @OMA.S_mo_445241.main := by
  intro γ C t₀ k _ _ hf
  rw [contact_iff _ _ _ hf, sep_iff t₀ k _ hf]
