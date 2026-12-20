import OMAStatements.S_mo_407141
namespace OMA.P_mo_407141
open Metric Filter Topology

lemma key {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup Y]
    (q : V →+ Y) (r : ℝ) (hr : 0 < r) (hinj : Set.InjOn q (ball 0 (2 * r))) (y : Y)
    (hy : ∀ n : ℕ, n • y ∈ q '' ball 0 r) : y = 0 := by
  obtain ⟨v, hv, hqv⟩ := hy 1
  rw [one_smul] at hqv
  subst hqv
  by_cases hv0 : v = 0
  · simp [hv0]
  exfalso
  rw [mem_ball_zero_iff] at hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hex : ∃ n : ℕ, r ≤ n * ‖v‖ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (r / ‖v‖)
    exact ⟨n, ((div_lt_iff₀ hpos).1 hn).le⟩
  classical
  have hn := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hn
    simp at hn
    linarith
  have hlt : ¬ r ≤ ((Nat.find hex - 1 : ℕ) : ℝ) * ‖v‖ := Nat.find_min hex (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hlt
  set n := Nat.find hex
  obtain ⟨w, hw, hqw⟩ := hy n
  rw [← map_nsmul] at hqw
  rw [mem_ball_zero_iff] at hw
  have hnv : ‖n • v‖ = n * ‖v‖ := by rw [← Nat.cast_smul_eq_nsmul ℝ n v, norm_smul, Real.norm_natCast]
  have := hinj (by rw [mem_ball_zero_iff]; linarith) (by rw [mem_ball_zero_iff, hnv]; push Not at hlt; nlinarith) hqw
  rw [this, hnv] at hw
  linarith

end OMA.P_mo_407141

open Metric Filter Topology OMA.P_mo_407141 in
/-- Near s₀ the difference f s - f s₀ maps compact X into q(ball r) (tube lemma); a subgroup
inside q(ball r) is trivial by injectivity on ball 2r, so f is locally constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_407141.main := by
  intro V X Y S _ _ _ _ _ _ _ _ _ q r hr hopen hinj f hf
  have hU : IsOpen (q '' ball 0 r) := hopen _ isOpen_ball
  have h0U : (0 : Y) ∈ q '' ball 0 r := ⟨0, mem_ball_self hr, map_zero q⟩
  have hloc : ∀ s₀, ∀ᶠ s in 𝓝 s₀, f s = f s₀ := by
    intro s₀
    have hc : Continuous (fun z : S × X => f z.1 z.2 - f s₀ z.2) :=
      hf.sub (hf.comp (continuous_const.prodMk continuous_snd))
    have hev : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ (Set.univ : Set X), f s x - f s₀ x ∈ q '' ball 0 r := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have := hc.continuousAt (x := (s₀, x))
      have hm : f s₀ x - f s₀ x ∈ q '' ball 0 r := by rw [sub_self]; exact h0U
      exact this.preimage_mem_nhds (hU.mem_nhds hm)
    filter_upwards [hev] with s hs
    ext x
    have := key q r hr hinj (f s x - f s₀ x) (fun n => by
      rw [smul_sub, ← map_nsmul, ← map_nsmul]
      exact hs _ (Set.mem_univ _))
    exact sub_eq_zero.1 this
  have hlc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 hloc
  exact ⟨hlc, fun _ s t => hlc.apply_eq_of_preconnectedSpace s t⟩
