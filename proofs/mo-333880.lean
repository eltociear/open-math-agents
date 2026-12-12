import OMAStatements.S_mo_333880
/-- The weight space is stable under the even/odd splitting since each component of an eigenvector is an eigenvector; P is the conjugate of id × (-id) under W ≃ U × D, and the supertrace identities follow from cyclicity of the trace. -/
theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hEO hE hO W U D
  have memW : ∀ x, x ∈ W ↔ ∀ h, ρ h x = μ h • x := by
    intro x
    simp [W, OMA.S_mo_333880.weight, Submodule.mem_iInf]
  have hc : IsCompl U D := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxD
      have h0 : (x : V) = 0 :=
        Submodule.disjoint_def.1 hEO.disjoint (x : V) hxU hxD
      exact Subtype.ext h0
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have hx0 : (x : V) ∈ E ⊔ O := hEO.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨e, he, o, ho, hx⟩ := Submodule.mem_sup.1 hx0
      have hxW := (memW x).1 x.2
      have heW : e ∈ W := by
        rw [memW]
        intro h
        have ha : ρ h e - μ h • e ∈ E := E.sub_mem (hE h e he) (E.smul_mem _ he)
        have hb : ρ h o - μ h • o ∈ O := O.sub_mem (hO h o ho) (O.smul_mem _ ho)
        have hab : ρ h e - μ h • e = -(ρ h o - μ h • o) := by
          have := hxW h
          rw [← hx, map_add, smul_add] at this
          rw [eq_neg_iff_add_eq_zero]
          calc ρ h e - μ h • e + (ρ h o - μ h • o)
              = (ρ h e + ρ h o) - (μ h • e + μ h • o) := by abel
            _ = 0 := by rw [this, sub_self]
        have hb' : ρ h e - μ h • e ∈ O := by rw [hab]; exact O.neg_mem hb
        exact sub_eq_zero.1 (Submodule.disjoint_def.1 hEO.disjoint _ ha hb')
      have hoW : o ∈ W := by
        have : o = (x : V) - e := by rw [← hx]; abel
        rw [this]; exact W.sub_mem x.2 heW
      exact Submodule.mem_sup.2 ⟨⟨e, heW⟩, he, ⟨o, hoW⟩, ho, Subtype.ext hx⟩
  refine ⟨memW, hc, ?_⟩
  intro hfin
  let e := Submodule.prodEquivOfIsCompl U D hc
  let P : Module.End ℂ W := e.conj (LinearMap.prodMap LinearMap.id (-LinearMap.id))
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have : e.symm x = (⟨x, hx⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left U D hc ⟨x, hx⟩
    rw [show P x = e (LinearMap.prodMap LinearMap.id (-LinearMap.id) (e.symm x)) from rfl, this]
    simp [e]
  · intro x hx
    have : e.symm x = (0, ⟨x, hx⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right U D hc ⟨x, hx⟩
    rw [show P x = e (LinearMap.prodMap LinearMap.id (-LinearMap.id) (e.symm x)) from rfl, this]
    simp [e]
  · exact LinearMap.trace_id ℂ W
  · simp only [OMA.S_mo_333880.strace, mul_one, P]
    have hD : LinearMap.trace ℂ D (-LinearMap.id) = -(Module.finrank ℂ D : ℂ) := by
      have h1 : LinearMap.trace ℂ D (-LinearMap.id) = -LinearMap.trace ℂ D LinearMap.id :=
        map_neg (LinearMap.trace ℂ D) LinearMap.id
      rw [h1, LinearMap.trace_id]
    rw [LinearMap.trace_conj', LinearMap.trace_prodMap', LinearMap.trace_id, sub_eq_add_neg]
    congr 1
  · intro A B hPA
    simp only [OMA.S_mo_333880.strace]
    rw [mul_sub, map_sub, sub_eq_zero]
    calc LinearMap.trace ℂ W (P * (A * B)) = LinearMap.trace ℂ W ((P * A) * B) := by
          rw [mul_assoc]
      _ = LinearMap.trace ℂ W ((A * P) * B) := by rw [hPA]
      _ = LinearMap.trace ℂ W (A * (P * B)) := by rw [mul_assoc]
      _ = LinearMap.trace ℂ W ((P * B) * A) := LinearMap.trace_mul_comm ℂ _ _
      _ = LinearMap.trace ℂ W (P * (B * A)) := by rw [mul_assoc]
  · intro A B hPA
    simp only [OMA.S_mo_333880.strace]
    rw [mul_add, map_add, add_eq_zero_iff_eq_neg]
    calc LinearMap.trace ℂ W (P * (A * B)) = LinearMap.trace ℂ W ((P * A) * B) := by
          rw [mul_assoc]
      _ = LinearMap.trace ℂ W (-(A * P) * B) := by rw [hPA]
      _ = -LinearMap.trace ℂ W (A * (P * B)) := by
        rw [show -(A * P) * B = -(A * (P * B)) from LinearMap.ext fun v => by simp]
        exact LinearMap.map_neg _ _
      _ = -LinearMap.trace ℂ W ((P * B) * A) := by rw [LinearMap.trace_mul_comm ℂ A]
      _ = -LinearMap.trace ℂ W (P * (B * A)) := by rw [mul_assoc]
