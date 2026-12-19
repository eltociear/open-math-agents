import OMAStatements.S_mo_144713
import Mathlib

open Filter Topology in
/-- The entire remainder tends to 0 at infinity (the principal parts do), so it vanishes by
Liouville; then induction on the fuel with card ≤ fuel unfolds the Wick recursion. -/
theorem OMA.solution : type_of% @OMA.S_mo_144713.main := by
  intro F hF0 hsing hdec
  have hrec : ∀ S : Finset ℂ, ∀ z ∉ S,
      F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z - w) ^ 2 := by
    intro S
    obtain ⟨H, hH, hE⟩ := hsing S
    have hsum : Tendsto (fun z => ∑ w ∈ S, F (S.erase w) / (z - w) ^ 2) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have := tendsto_finsetSum S (fun w _ => (tendsto_const_nhds (x := F (S.erase w))).mul
        (tendsto_inv₀_cobounded.comp ((tendsto_pow_cobounded_cobounded two_ne_zero).comp
          (tendsto_sub_const_cobounded w))))
      simpa [div_eq_mul_inv, Function.comp_def] using this
    have hHt : Tendsto H (cocompact ℂ) (𝓝 0) := by
      have h1 := (hdec S).sub hsum
      rw [sub_zero] at h1
      apply h1.congr'
      have hev : ∀ᶠ z in cocompact ℂ, z ∈ ((S : Set ℂ))ᶜ :=
        S.finite_toSet.isCompact.compl_mem_cocompact
      filter_upwards [hev] with z hz
      rw [hE z hz]; ring
    have hH0 := hH.eq_const_of_tendsto_cocompact hHt
    intro z hz
    rw [hE z hz, hH0]; simp
  refine ⟨hrec, ?_⟩
  have key : ∀ f : ℕ, ∀ S : Finset ℂ, S.card ≤ f → F S = OMA.S_mo_144713.wick f S := by
    intro f
    induction f with
    | zero =>
      intro S hS
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this; simp [OMA.S_mo_144713.wick, hF0]
    | succ k ih =>
      intro S hS
      by_cases h : S.Nonempty
      · rw [OMA.S_mo_144713.wick, dif_pos h]
        dsimp only
        have hz : h.choose ∈ S := h.choose_spec
        conv_lhs => rw [← Finset.insert_erase hz]
        rw [hrec (S.erase h.choose) h.choose (Finset.notMem_erase _ S)]
        apply Finset.sum_congr rfl
        intro w hw
        rw [ih]
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hz]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h; simp [OMA.S_mo_144713.wick, hF0]
  intro S
  exact key S.card S le_rfl
