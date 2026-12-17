import OMAStatements.S_mo_302796
import Mathlib

namespace OMA.P_mo_302796

open Module Filter Topology OMA.S_mo_302796

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem extendCov_apply (p : Cov E) (r : ℝ) (x : E × ℝ) :
    extendCov p r x = p x.1 + r * x.2 := by
  simp [extendCov]

@[simp] theorem restrictCov_apply (p : Cov (E × ℝ)) (x : E) :
    restrictCov p x = p (x, 0) := rfl

theorem extend_restrict (p : Cov (E × ℝ)) : extendCov (restrictCov p) (p (0, 1)) = p := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [extendCov_apply, restrictCov_apply]
  have : x = (x.1, (0:ℝ)) + x.2 • ((0:E), (1:ℝ)) := by ext <;> simp
  conv_rhs => rw [this, map_add, map_smul]
  simp [mul_comm]

theorem restrict_extend (p : Cov E) (r : ℝ) :
    restrictCov (extendCov p r) = p ∧ extendCov p r (0, 1) = r := by
  refine ⟨?_, by simp⟩
  ext x; simp

/-- the linear functional `y ↦ y.2.1 a` on jets -/
noncomputable def ev (a : E) : Jet E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ a).comp
    ((ContinuousLinearMap.fst ℝ (Cov E) ℝ).comp (ContinuousLinearMap.snd ℝ E (Cov E × ℝ)))

theorem ev_apply (a : E) (y : Jet E) : ev a y = y.2.1 a := rfl

theorem fderiv_contact (j w : Jet E) :
    fderiv ℝ (fun y => contact y w) j = -ev w.1 := by
  have : (fun y : Jet E => contact y w) = fun y => w.2.2 - ev w.1 y := by
    funext y; simp [contact, liouville, ev_apply]
  rw [this, fderiv_const_sub]
  exact congrArg Neg.neg (ev w.1).fderiv

theorem fderiv_liouville (j w : Jet E) :
    fderiv ℝ (fun y => liouville y w) j = ev w.1 := by
  have : (fun y : Jet E => liouville y w) = fun y => ev w.1 y := by
    funext y; simp [liouville, ev_apply]
  rw [this]
  exact (ev w.1).fderiv

theorem ext_contact (j v w : Jet E) : exterior contact j v w = w.2.1 v.1 - v.2.1 w.1 := by
  simp only [exterior, fderiv_contact, neg_apply, ev_apply]
  ring

theorem ext_liouville (j v w : Jet E) : exterior liouville j v w = -exterior contact j v w := by
  rw [ext_contact]
  simp only [exterior, fderiv_liouville, ev_apply]
  ring

end OMA.P_mo_302796

open Module Filter Topology OMA.S_mo_302796 OMA.P_mo_302796 in
/-- Coordinate computations: restriction/extension of covectors, linear functionals vanishing on a
hyperplane, a local minimum kills a derivative coordinate, and a Lagrangian quotient is the dual. -/
theorem OMA.solution : type_of% @OMA.S_mo_302796.main := by
  intro E _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{ toFun := fun p => (restrictCov p, p (0, 1))
              invFun := fun q => extendCov q.1 q.2
              map_add' := fun a b => by ext <;> simp [restrictCov]
              map_smul' := fun t a => by ext <;> simp [restrictCov]
              left_inv := fun p => extend_restrict p
              right_inv := fun q => by
                obtain ⟨h1, h2⟩ := restrict_extend q.1 q.2
                exact Prod.ext h1 h2 }, fun p => rfl, fun p r => rfl⟩
  · intro q
    constructor
    · intro hq
      refine ⟨(q.1.1, restrictCov q.2, q.2 (0, 1)), ?_, ?_⟩
      · simp only [includeJet, extend_restrict]
        ext <;> simp [hq]
      · intro j hj
        have h1 : (j.1, (0:ℝ)) = q.1 := congrArg Prod.fst hj
        have h2 : extendCov j.2.1 j.2.2 = q.2 := congrArg Prod.snd hj
        obtain ⟨a, b⟩ := restrict_extend j.2.1 j.2.2
        rw [h2] at a b
        rw [← h1]
        ext <;> simp [← a, ← b]
    · rintro ⟨j, hj, -⟩
      rw [← hj]; rfl
  · intro L
    constructor
    · intro h
      refine ⟨L (((0:E), (1:ℝ)), 0), ?_, ?_⟩
      · intro v
        have hv : v = ((v.1.1, 0), v.2) + v.1.2 • (((0:E), (1:ℝ)), 0) := by
          ext <;> simp
        rw [hv, map_add, map_smul, h _ rfl]
        simp [mul_comm]
      · intro c hc
        have := hc (((0:E), (1:ℝ)), 0)
        simp at this
        exact this.symm
    · rintro ⟨c, hc, -⟩ v hv
      rw [hc v, hv, mul_zero]
  · intro g hg k
    constructor
    · intro h
      apply hg
      have := h (((0 : E), (0:ℝ)), k) rfl
      simpa using this
    · rintro rfl v hv
      simp [hv]
  · intro F x hF hmin hx hsurj
    have hloc : IsLocalMin (fun y => (F y).1.2) x := by
      filter_upwards [hmin] with y hy
      rw [hx]; exact hy
    let π : Cot E →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) (Cov (E × ℝ)))
    have hd : HasFDerivAt (fun y => (F y).1.2) (π.comp (fderiv ℝ F x)) x :=
      π.hasFDerivAt.comp x hF.hasFDerivAt
    have h0 := hloc.hasFDerivAt_eq_zero hd
    obtain ⟨v, hv⟩ := hsurj (((0:E), (1:ℝ)), 0)
    have := congrArg (fun L : Cot E →L[ℝ] ℝ => L v) h0
    simp [π, hv] at this
  · intro j
    refine ⟨fun v => ?_, fun v w => ⟨ext_contact j v w, ext_liouville j v w⟩, fun v => ?_, ?_, ?_⟩
    · simp [includeJet, liouville]
    · simp only [ext_contact]
      constructor
      · intro h
        have h1 : v.1 = 0 := by
          by_contra hne
          obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
          have := h (0, f, 0)
          simp at this
          exact hf this
        refine ⟨h1, ?_⟩
        ext x
        have := h (x, 0, 0)
        simp [h1] at this
        simpa using this
      · rintro ⟨h1, h2⟩ w
        simp [h1, h2]
    · simp [contact, liouville]
    · simp [liouville]
  · intro W _ _ Ω hΩ i hi hlag
    let φ : W →ₗ[ℝ] Cov (E × ℝ) :=
      { toFun := fun w => LinearMap.toContinuousLinearMap ((Ω w).comp i)
        map_add' := fun a b => by ext v <;> simp
        map_smul' := fun t a => by ext v <;> simp }
    have hφ : ∀ w v, φ w v = Ω w (i v) := fun w v => rfl
    have hker : LinearMap.range i = LinearMap.ker φ := by
      ext w
      rw [LinearMap.mem_ker, ← hlag w]
      constructor
      · intro h; refine ContinuousLinearMap.ext fun v => ?_; rw [hφ]; exact h v
      · intro h v; rw [← hφ, h]; rfl
    have hsurj : Function.Surjective φ := by
      intro ψ
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
      refine ⟨Ω.symm (ψ.toLinearMap.comp g), ?_⟩
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hφ]; simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply g i, hg]; rfl
    refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj), ?_⟩
    intro w v
    simp [hφ]
