import OMAStatements.S_mo_290277

namespace OMA.P_mo_290277
open OMA.S_mo_290277

lemma key (u v : Phase) (hu : u.2 = 0) (hv : v.2 = 0) (h : omega u v = 0) :
    ¬ independent u v := by
  rcases u with ⟨⟨u1, u2⟩, u3⟩
  rcases v with ⟨⟨v1, v2⟩, v3⟩
  simp only at hu hv
  subst hu hv
  simp only [omega, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, add_zero] at h
  intro hi
  by_cases h1 : u1 = 0 ∧ v1 = 0
  · obtain ⟨rfl, rfl⟩ := h1
    have h2 := hi v2 (-u2) (by ext <;> simp <;> ring)
    obtain ⟨rfl, hu2⟩ := h2
    have hu2' : u2 = 0 := by linarith
    subst hu2'
    have := hi 1 0 (by ext <;> simp)
    exact one_ne_zero this.1
  · have h2 := hi v1 (-u1) (by ext <;> simp <;> linarith)
    exact h1 ⟨by linarith [h2.2], h2.1⟩

end OMA.P_mo_290277

theorem OMA.solution : type_of% @OMA.S_mo_290277.main := by
  open OMA.S_mo_290277 in
  refine ⟨fun a b ha => ⟨?_, ?_, ?_, ?_, ?_⟩, fun r s z u => ⟨?_, ?_⟩, fun z hz => ?_,
    fun F G z => ?_⟩
  · intro c d hc z
    ext <;> simp [act] <;> field_simp <;> ring
  · intro z
    constructor
    · ext <;> simp [act]
    · ext <;> simp [act] <;> field_simp <;> ring
  · intro h
    have h0 := h 0
    have h1 := h ((1, 0), (0, 0))
    simp [act, Prod.ext_iff] at h0 h1
    subst h0
    simpa using h1
  · intro u v
    simp only [omega, act]
    field_simp
    ring
  · intro z
    simp only [J, act, Prod.mk.injEq]
    constructor
    · field_simp
    · trivial
  · have h1 : HasDerivAt (fun t : ℝ => (1 + t * r) * z.1.1 + t * s) (r * z.1.1 + s) 0 := by
      have := ((((hasDerivAt_id (0:ℝ)).mul_const r).const_add 1).mul_const z.1.1).add
        ((hasDerivAt_id (0:ℝ)).mul_const s)
      exact this.congr_deriv (by simp <;> ring)
    have h2 : HasDerivAt (fun t : ℝ => z.1.2 / (1 + t * r)) (-r * z.1.2) 0 := by
      have := (hasDerivAt_const (0:ℝ) z.1.2).div
        (((hasDerivAt_id (0:ℝ)).mul_const r).const_add 1) (by simp)
      exact this.congr_deriv (by simp <;> ring)
    have h3 := (h1.prodMk h2).prodMk (hasDerivAt_const (0:ℝ) z.2)
    exact h3
  · have : (fun t : ℝ => r * (J (z + t • u)).1 + s * (J (z + t • u)).2) =
        fun t : ℝ => r * ((z.1.1 + t * u.1.1) * (z.1.2 + t * u.1.2)) + s * (z.1.2 + t * u.1.2) := by
      funext t
      simp [J]
    rw [this]
    have hA := ((hasDerivAt_id (0:ℝ)).mul_const u.1.1).const_add z.1.1
    have hB := ((hasDerivAt_id (0:ℝ)).mul_const u.1.2).const_add z.1.2
    have := ((hA.mul hB).const_mul r).add (hB.const_mul s)
    exact this.congr_deriv (by simp [omega] <;> ring)
  · intro u v
    have hu : u = ((z.1.2, z.1.1), (0, 0)) := by
      simp [u, gradient, J]
    have hv : v = ((0, 1), (0, 0)) := by
      simp [v, gradient, J]
    rw [hu, hv]
    refine ⟨?_, by simp [omega]⟩
    intro r' s' h
    simp [Prod.ext_iff] at h
    have hr : r' = 0 := by
      rcases h.1 with h | h
      · exact h
      · exact absurd h hz
    subst hr
    simpa using h
  · intro u v h
    apply OMA.P_mo_290277.key u v _ _ h
    · simp [u, gradient, J]
    · simp [v, gradient, J]
