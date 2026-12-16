import OMAStatements.S_mo_126556
import Mathlib

namespace OMA.P_mo_126556

open OMA.S_mo_126556

lemma line (F : ℝ → ℝ → ℝ) (hF : Differentiable ℝ (Function.uncurry F)) (a b : ℝ) :
    HasDerivAt (fun s => F s (b + s)) (fderiv ℝ (Function.uncurry F) (a, b + a) (1, 1)) a := by
  have hγ : HasDerivAt (fun s : ℝ => (s, b + s)) ((1 : ℝ), (1 : ℝ)) a :=
    (hasDerivAt_id a).prodMk ((hasDerivAt_id a).const_add b)
  have := (hF (a, b + a)).hasFDerivAt.comp_hasDerivAt a hγ
  exact this

lemma line' (F : ℝ → ℝ → ℝ) (hF : Differentiable ℝ (Function.uncurry F)) (t x s : ℝ) :
    HasDerivAt (fun s => F s (x - t + s)) (fderiv ℝ (Function.uncurry F) (s, x - t + s) (1, 1)) s :=
  line F hF s (x - t)

lemma reaction_deriv : HasDerivAt reaction 1 1 := by
  show HasDerivAt (fun u => u * Real.log u) 1 1
  have h := (hasDerivAt_id' (1:ℝ)).mul (Real.hasDerivAt_log one_ne_zero)
  rw [show (1:ℝ) * Real.log 1 + 1 * 1⁻¹ = 1 by simp] at h
  exact h

end OMA.P_mo_126556

open OMA.S_mo_126556 OMA.P_mo_126556 in
/-- Along characteristics s ↦ (s, x - t + s) the transport equations become ODEs whose
integrating factor e^{-s} gives a constant; the remaining parts are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_126556.main := by
  have hd1 : deriv reaction 1 = 1 := reaction_deriv.deriv
  refine ⟨?_, ?_, reaction_deriv, ?_, ?_, ?_, ?_⟩
  · unfold reaction
    rw [Real.log_one]
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    intro h; nlinarith
  · refine ⟨by fun_prop, ?_⟩
    intro t x
    have hc : Function.uncurry (fun (_ : ℝ) (_ : ℝ) => (1:ℝ)) = fun _ => 1 := by
      funext p; rfl
    rw [hc]
    simp [reaction]
  · intro f hf hpos u
    have hdiffE : Differentiable ℝ (Function.uncurry (evolution f)) := by
      intro p
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.log (f (p.2 - p.1))) p := by
        exact ((hf _).comp p (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.2 - p.1) p)).log
          (hpos _).ne'
      show DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.exp (Real.exp p.1 * Real.log (f (p.2 - p.1)))) p
      fun_prop
    constructor
    · rintro ⟨⟨hu, hsol⟩, hup, hu0⟩
      funext t x
      set φ : ℝ → ℝ := fun s => u s (x - t + s) with hφ
      have hφd : ∀ s, HasDerivAt φ (reaction (φ s)) s := by
        intro s
        have := line' u hu t x s
        rw [hsol] at this
        exact this
      set ψ : ℝ → ℝ := fun s => Real.exp (-s) * Real.log (φ s) with hψ
      have hψd : ∀ s, HasDerivAt ψ 0 s := by
        intro s
        have h1 := ((hasDerivAt_neg s).exp).mul ((hφd s).log (hup _ _).ne')
        have : φ s ≠ 0 := (hup _ _).ne'
        have e : Real.exp (-s) * -1 * Real.log (φ s) + Real.exp (-s) * (reaction (φ s) / φ s) = 0 := by
          unfold reaction
          field_simp
          ring
        rw [e] at h1
        exact h1
      have hc := is_const_of_deriv_eq_zero (fun s => (hψd s).differentiableAt)
        (fun s => (hψd s).deriv) t 0
      simp only [hψ, hφ, neg_zero, Real.exp_zero, one_mul, add_zero] at hc
      have hx : x - t + t = x := by ring
      rw [hx, hu0] at hc
      have hlog : Real.log (u t x) = Real.exp t * Real.log (f (x - t)) := by
        have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
        calc Real.log (u t x) = Real.exp t * (Real.exp (-t) * Real.log (u t x)) := by
              rw [← mul_assoc, this, one_mul]
          _ = _ := by rw [hc]
      unfold evolution
      rw [← hlog, Real.exp_log (hup _ _)]
    · rintro rfl
      refine ⟨⟨hdiffE, ?_⟩, ?_, ?_⟩
      · intro t x
        have h1 := line' (evolution f) hdiffE t x t
        have hx : x - t + t = x := by ring
        rw [hx] at h1
        have h2 : HasDerivAt (fun s => evolution f s (x - t + s))
            (Real.exp (Real.exp t * Real.log (f (x - t))) *
              (Real.exp t * Real.log (f (x - t)))) t := by
          have hfun : (fun s => evolution f s (x - t + s)) =
              fun s => Real.exp (Real.exp s * Real.log (f (x - t))) := by
            funext s; simp only [evolution]; ring_nf
          rw [hfun]
          have := ((Real.hasDerivAt_exp t).mul_const (Real.log (f (x - t)))).exp
          simpa using this
        rw [h1.unique h2]
        simp [reaction, evolution, Real.log_exp]
      · intro t x; exact Real.exp_pos _
      · funext x; simp [evolution, Real.exp_log (hpos x)]
  · intro v hv w
    have hdiffT : Differentiable ℝ (Function.uncurry (tangentEvolution v)) := by
      intro p
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => v (p.2 - p.1)) p :=
        (hv _).comp p (by fun_prop)
      show DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.exp p.1 * v (p.2 - p.1)) p
      fun_prop
    constructor
    · rintro ⟨⟨hw, hsol⟩, hw0⟩
      funext t x
      set φ : ℝ → ℝ := fun s => w s (x - t + s) with hφ
      have hφd : ∀ s, HasDerivAt φ (φ s) s := by
        intro s
        have := line' w hw t x s
        rw [hsol] at this
        simp only [hd1, one_mul] at this
        exact this
      set ψ : ℝ → ℝ := fun s => Real.exp (-s) * φ s with hψ
      have hψd : ∀ s, HasDerivAt ψ 0 s := by
        intro s
        have h1 := ((hasDerivAt_neg s).exp).mul (hφd s)
        rw [show Real.exp (-s) * -1 * φ s + Real.exp (-s) * φ s = 0 by ring] at h1
        exact h1
      have hc := is_const_of_deriv_eq_zero (fun s => (hψd s).differentiableAt)
        (fun s => (hψd s).deriv) t 0
      simp only [hψ, hφ, neg_zero, Real.exp_zero, one_mul, add_zero] at hc
      have hx : x - t + t = x := by ring
      rw [hx, hw0] at hc
      have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      unfold tangentEvolution
      calc w t x = Real.exp t * (Real.exp (-t) * w t x) := by rw [← mul_assoc, this, one_mul]
        _ = _ := by rw [hc]
    · rintro rfl
      refine ⟨⟨hdiffT, ?_⟩, ?_⟩
      · intro t x
        have h1 := line' (tangentEvolution v) hdiffT t x t
        have hx : x - t + t = x := by ring
        rw [hx] at h1
        have h2 : HasDerivAt (fun s => tangentEvolution v s (x - t + s))
            (Real.exp t * v (x - t)) t := by
          have hfun : (fun s => tangentEvolution v s (x - t + s)) =
              fun s => Real.exp s * v (x - t) := by
            funext s; show Real.exp s * v (x - t + s - s) = _; rw [add_sub_cancel_right]
          rw [hfun]
          exact (Real.hasDerivAt_exp t).mul_const _
        rw [h1.unique h2]
        simp [hd1, tangentEvolution]
      · funext x; simp [tangentEvolution]
  · intro v t x
    have hfun : (fun ε => evolution (fun y => Real.exp (ε * v y)) t x) =
        fun ε => Real.exp (ε * (Real.exp t * v (x - t))) := by
      funext ε; simp only [evolution, Real.log_exp]; ring_nf
    rw [hfun]
    have := ((hasDerivAt_id (0:ℝ)).mul_const (Real.exp t * v (x - t))).exp
    simpa [tangentEvolution] using this
  · intro v hv hb hne
    obtain ⟨M, hM⟩ := hb
    have hrange : ∀ t, Set.range (fun x => |tangentEvolution v t x|) =
        (fun y => Real.exp t * y) '' Set.range (fun x => |v x|) := by
      intro t
      ext z
      simp only [Set.mem_range, Set.mem_image, tangentEvolution]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨|v (x - t)|, ⟨x - t, rfl⟩, by rw [abs_mul, abs_of_pos (Real.exp_pos t)]⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨y + t, by rw [abs_mul, abs_of_pos (Real.exp_pos t)]; simp⟩
    have hSn : ∀ t, supNorm (tangentEvolution v t) = Real.exp t * supNorm v := by
      intro t
      unfold supNorm
      rw [hrange t]
      have := Real.sSup_smul_of_nonneg (Real.exp_pos t).le (Set.range (fun x => |v x|))
      rw [← Set.image_smul] at this
      simpa [smul_eq_mul] using this
    have hbdd : BddAbove (Set.range (fun x => |v x|)) := ⟨M, hM⟩
    have hSpos : 0 < supNorm v := by
      obtain ⟨y, hy⟩ : ∃ y, v y ≠ 0 := by
        by_contra hc; push_neg at hc; exact hne (funext hc)
      exact lt_of_lt_of_le (abs_pos.mpr hy) (le_csSup hbdd ⟨y, rfl⟩)
    refine ⟨hSn, ?_, ?_⟩
    · intro t
      refine ⟨?_, by rw [hSn t]; positivity⟩
      rw [BoundedProfile, hrange t]
      exact ⟨Real.exp t * M, by
        rintro _ ⟨y, hy, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM hy) (Real.exp_pos t).le⟩
    · apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      rw [hSn t, hSn 0, Real.exp_zero, one_mul, mul_div_assoc, div_self hSpos.ne', mul_one,
        Real.log_exp, div_self ht.ne']
