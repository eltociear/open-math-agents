import OMAStatements.S_mo_287992
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Pi
open Set Topology Filter OMA.S_mo_287992

namespace OMA.P_mo_287992

theorem holo_diff {n : ℕ} {Z : Set (Point n)} (hZ : IsOpen Z) {g : Point n → ℂ}
    (hg : Holomorphic Z g) {x : Point n} (hx : x ∈ Z) : DifferentiableAt ℂ g x := by
  obtain ⟨G, hG, hgG⟩ := hg x hx
  rw [hZ.nhdsWithin_eq hx] at hgG
  exact hG.self_of_nhds.congr_of_eventuallyEq hgG

end OMA.P_mo_287992

/-- Counterexample: ℂ² minus the origin (Hartogs: by the one-variable maximum principle on discs
w ↦ (w, t), the hull of {|z₀| = 1, |z₁| ≤ 1} contains (0, t) for all small t ≠ 0, so it is not
closed). Criterion: the hull is bounded via the coordinate functions, and if its closure avoids
the frontier it stays in U, hence in Z by continuity of fᵢ, hence in the hull by continuity of
the local extensions; closed and bounded gives compact. -/
theorem OMA.solution : type_of% @OMA.S_mo_287992.main := by
  refine ⟨?_, ?_⟩
  · have hr : 1 < Module.rank ℝ (Fin 2 → ℂ) := by
      have := LinearMap.rank_le_of_injective (LinearMap.single ℝ (fun _ : Fin 2 => ℂ) 0)
        (fun a b hab => Pi.single_injective (M := fun _ : Fin 2 => ℂ) 0 hab)
      rw [Complex.rank_real_complex] at this
      exact lt_of_lt_of_le (by norm_num) this
    refine ⟨2, 0, {0}ᶜ, fun i => i.elim0, isOpen_compl_singleton,
      isConnected_compl_singleton_of_one_lt_rank hr 0, fun i => i.elim0, ?_⟩
    intro hS
    have hZ : ZeroLocus ({0}ᶜ : Set (Point 2)) (fun i : Fin 0 => i.elim0) = {0}ᶜ := by
      ext x; simp [ZeroLocus]
    unfold Stein at hS
    rw [hZ] at hS
    let K : Set (Point 2) := {x | ‖x 0‖ = 1 ∧ ‖x 1‖ ≤ 1}
    have hKZ : K ⊆ {0}ᶜ := by
      intro x hx h0
      rw [Set.mem_singleton_iff] at h0
      have := hx.1
      rw [h0] at this
      simp at this
    have hKc : IsCompact K := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact (isClosed_eq (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
          (isClosed_le (continuous_norm.comp (continuous_apply 1)) continuous_const)
      · refine (Metric.isBounded_closedBall (x := (0 : Point 2)) (r := 1)).subset ?_
        intro x hx
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i
        · exact hx.1.le
        · exact hx.2
    have hmem : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 1 → (![0, t] : Point 2) ∈ HolHull ({0}ᶜ) K := by
      intro t ht0 ht1
      have hne : ∀ w : ℂ, (![w, t] : Point 2) ∈ ({0}ᶜ : Set (Point 2)) := by
        intro w h
        rw [Set.mem_singleton_iff] at h
        have := congrFun h 1
        simp at this
        exact ht0 this
      refine ⟨hne 0, fun g hg c hc => ?_⟩
      have hφ : Differentiable ℂ (fun w : ℂ => (![w, t] : Point 2)) := by
        rw [differentiable_pi]; intro i; fin_cases i
        · simp
        · simp
      have hd : Differentiable ℂ (fun w : ℂ => g ![w, t]) := fun w =>
        (OMA.P_mo_287992.holo_diff isOpen_compl_singleton hg (hne w)).comp w (hφ w)
      have h0mem : (0:ℂ) ∈ closure (Metric.ball (0:ℂ) 1) :=
        subset_closure (Metric.mem_ball_self one_pos)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hd.diffContOnCl (fun z hz => ?_) h0mem
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hz
      apply hc
      exact ⟨by simpa using hz, by simpa using ht1⟩
    have hcl := (hS K hKZ hKc).isClosed
    have hlim : Tendsto (fun m : ℕ => (![0, ((1/((m:ℝ)+1) : ℝ) : ℂ)] : Point 2)) atTop
        (𝓝 ![0, 0]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simp
      · have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Function.comp_def] using this
    have hpos : ∀ m : ℕ, (0:ℝ) < 1/((m:ℝ)+1) := fun m => by positivity
    have h0 := hcl.mem_of_tendsto hlim (Eventually.of_forall fun m => hmem _
      (Complex.ofReal_ne_zero.2 (hpos m).ne')
      (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos m)]
        exact div_le_one_of_le₀ (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]) (by positivity)))
    exact h0.1 (Set.mem_singleton_iff.2 (by ext i; fin_cases i <;> rfl))
  · intro n r U f hU hUc hf
    have hZU : ZeroLocus U f ⊆ U := fun x hx => hx.1
    constructor
    · intro hS K hKZ hK
      have hc := (hS K hKZ hK).isClosed
      rw [hc.closure_eq, hU.frontier_eq, Set.disjoint_left]
      intro x hx hx'
      exact hx'.2 (hZU hx.1)
    · intro h K hKZ hK
      have hsub : HolHull (ZeroLocus U f) K ⊆ ZeroLocus U f := fun x hx => hx.1
      apply Metric.isCompact_of_isClosed_isBounded
      · apply isClosed_of_closure_subset
        intro z hz
        have hzU : z ∈ U := by
          have h1 : z ∈ closure U := closure_mono (hsub.trans hZU) hz
          rw [closure_eq_self_union_frontier] at h1
          rcases h1 with h1 | h1
          · exact h1
          · exact absurd h1 (Set.disjoint_left.1 (h K hKZ hK) hz)
        have hzZ : z ∈ ZeroLocus U f := by
          refine ⟨hzU, fun i => ?_⟩
          have hca : ContinuousAt (f i) z := (hf i).continuousOn.continuousAt (hU.mem_nhds hzU)
          have h2 := mem_closure_image hca hz
          have hsubs : f i '' HolHull (ZeroLocus U f) K ⊆ {0} := by
            rintro _ ⟨y, hy, rfl⟩; exact hy.1.2 i
          have h3 := closure_mono hsubs h2
          rwa [closure_singleton] at h3
        refine ⟨hzZ, fun g hg c hc => ?_⟩
        obtain ⟨G, hG, hgG⟩ := hg z hzZ
        have hGc : ContinuousAt G z := hG.self_of_nhds.continuousAt
        have hgz : g z = G z := hgG.eq_of_nhdsWithin hzZ
        rw [hgz]
        have : (𝓝[HolHull (ZeroLocus U f) K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
        have ht : Tendsto (fun y => ‖G y‖) (𝓝[HolHull (ZeroLocus U f) K] z) (𝓝 ‖G z‖) :=
          hGc.norm.tendsto.mono_left nhdsWithin_le_nhds
        apply le_of_tendsto ht
        have hev : ∀ᶠ y in 𝓝[HolHull (ZeroLocus U f) K] z, g y = G y :=
          hgG.filter_mono (nhdsWithin_mono z hsub)
        filter_upwards [hev, self_mem_nhdsWithin] with y hy hyH
        rw [← hy]
        exact hyH.2 g hg c hc
      · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine (Metric.isBounded_closedBall (x := (0 : Point n)) (r := max R 0)).subset ?_
        intro z hz
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
        intro i
        have hgi : Holomorphic (ZeroLocus U f) (fun x : Point n => x i) := fun x _ =>
          ⟨fun x => x i, Eventually.of_forall (fun y => (differentiable_apply i) y),
            EventuallyEq.rfl⟩
        refine hz.2 _ hgi (max R 0) (fun w hw => ?_)
        have h1 := hR hw
        rw [mem_closedBall_zero_iff] at h1
        exact (norm_le_pi_norm w i).trans (h1.trans (le_max_left _ _))
