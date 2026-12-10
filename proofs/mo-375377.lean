import OMAStatements.S_mo_375377
open OMA.S_mo_375377 in
/-- Trivial action: every vector and functional is fixed by G itself; G compact open with infinite-dimensional fixed space; a functional on the full dual killing all coordinate functionals but not the sum-of-coefficients functional is smooth but not an evaluation. -/
theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  intro G _ _ _ _
  set π := Representation.trivial ℂ G (ℕ →₀ ℂ) with hπ
  have hd : ∀ (g : G) (f : Module.Dual ℂ (ℕ →₀ ℂ)), Representation.dual π g f = f := by
    intro g f; ext x; simp [π, Representation.dual_apply, Module.Dual.transpose_apply]
  have hC : contragredient π = ⊤ := by
    rw [Submodule.eq_top_iff']; intro f
    exact ⟨⊤, fun k _ => hd k f⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.eq_top_iff']; intro x
    exact ⟨⊤, fun k _ => Representation.trivial_apply _ _ _⟩
  · rintro ⟨_, h⟩
    have hK := h ⊤ (by simpa using (isCompact_univ : IsCompact (Set.univ : Set G)))
    have hfix : fixedBy (⊤ : OpenSubgroup G).toSubgroup π = ⊤ := by
      rw [Submodule.eq_top_iff']; intro x
      simp [fixedBy, Submodule.mem_iInf, π, Representation.trivial_apply]
    have : Module.Finite ℂ (ℕ →₀ ℂ) :=
      Module.Finite.equiv ((LinearEquiv.ofEq _ _ hfix).trans Submodule.topEquiv)
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
    exact not_finite ℕ
  · let e : ℕ → contragredient π := fun n => ⟨Finsupp.lapply n, by rw [hC]; trivial⟩
    let f1 : contragredient π :=
      ⟨Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)), by rw [hC]; trivial⟩
    set p := Submodule.span ℂ (Set.range e) with hp
    have hvan : ∀ x ∈ p, ∃ N : ℕ, ∀ m, N ≤ m → x.1 (Finsupp.single m 1) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        refine ⟨n + 1, fun m hm => ?_⟩
        simp only [e, Finsupp.lapply_apply]
        rw [Finsupp.single_apply, if_neg (by omega)]
      | zero => exact ⟨0, fun m _ => rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨N₁, h₁⟩ := hx; obtain ⟨N₂, h₂⟩ := hy
        refine ⟨max N₁ N₂, fun m hm => ?_⟩
        simp only [Submodule.coe_add, LinearMap.add_apply]
        rw [h₁ m (le_of_max_le_left hm), h₂ m (le_of_max_le_right hm), add_zero]
      | smul a x _ hx =>
        obtain ⟨N, h⟩ := hx
        refine ⟨N, fun m hm => ?_⟩
        simp only [Submodule.coe_smul, LinearMap.smul_apply]
        rw [h m hm, smul_zero]
    have hf1 : f1 ∉ p := by
      intro hm
      obtain ⟨N, hN⟩ := hvan f1 hm
      have := hN N le_rfl
      simp [f1, Finsupp.linearCombination_single] at this
    obtain ⟨Φ, hΦ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hf1 inferInstance
    refine ⟨Φ, ⟨⊤, fun k _ f h => ?_⟩, ?_⟩
    · congr 1
    · intro v hv
      have he : ∀ n, Φ (e n) = 0 := by
        intro n
        have := Submodule.mem_map_of_mem (f := Φ) (Submodule.subset_span ⟨n, rfl⟩ : e n ∈ p)
        rw [hmap] at this
        simpa using this
      have hv0 : v = 0 := by
        ext n
        have := he n
        rw [hv] at this
        simpa [evalContra, e] using this
      apply hΦ
      rw [hv, hv0]
      simp [evalContra]
