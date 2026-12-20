import OMAStatements.S_mo_343502

namespace OMA.P_mo_343502
open OMA.S_mo_343502

theorem schur {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* Module.End ℂ V) (hI : IsIrrep ρ) (A : Module.End ℂ V)
    (hA : ∀ g, A * ρ g = ρ g * A) : ∃ c : ℂ, ∀ v, A v = c • v := by
  have := hI.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
  refine ⟨μ, fun v => ?_⟩
  have hW := hI.2 (A.eigenspace μ) (by
    intro g w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have := congrArg (fun F : Module.End ℂ V => F w) (hA g)
    simp only [Module.End.mul_apply] at this
    rw [this, hw, map_smul])
  rcases hW with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hμ)
  · have : v ∈ A.eigenspace μ := h ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp this

theorem mem_of_eq {α : Type*} (R : Subalgebra ℂ (α → ℂ)) (F : α → ℂ) (n : ℕ) (a : Fin n → R)
    (c : Fin n → ℂ) (h : ∀ x, F x = ∑ i, (a i).val x * c i) : F ∈ R := by
  have : F = ∑ i, c i • (a i).val := by
    funext x; rw [h x, Finset.sum_apply]; simp [mul_comm]
  rw [this]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (a i).2 _

end OMA.P_mo_343502

/-- Schur's lemma makes the central image of Z act by a rational character χ, giving σ by restriction to D; conversely χ⊗σ descends through the finite-kernel surjection by well-definedness; intertwining splits into equality of central characters and intertwining of σ. -/
theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  open OMA.S_mo_343502 in
  intro Z D G _ _ _ V _ _ P _
  have hcomm : ∀ z d, P.π (z, d) = P.π (z, 1) * P.π (1, d) := by
    intro z d; rw [← map_mul]; simp
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hQ hI
    have := hI.1
    have hc : ∀ z, ∃ c : ℂ, ∀ v, ρ (P.π (z, 1)) v = c • v := by
      intro z
      refine OMA.P_mo_343502.schur ρ hI _ fun g => ?_
      obtain ⟨⟨z', d'⟩, rfl⟩ := P.onto g
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 2
      ext <;> simp [mul_comm]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv₀
    have hμ : ∀ z v, ρ (P.π (z, 1)) v = l (ρ (P.π (z, 1)) v₀) • v := by
      intro z v
      obtain ⟨c, hc⟩ := hc z
      rw [hc, hc, map_smul, hl, smul_eq_mul, mul_one]
    let μ : Z →* ℂ :=
      { toFun := fun z => l (ρ (P.π (z, 1)) v₀)
        map_one' := by
          show l (ρ (P.π 1) v₀) = 1
          rw [map_one, map_one]; exact hl
        map_mul' := by
          intro z z'
          show l (ρ (P.π (z * z', 1)) v₀) = l (ρ (P.π (z, 1)) v₀) * l (ρ (P.π (z', 1)) v₀)
          have : P.π (z * z', 1) = P.π (z, 1) * P.π (z', 1) := by rw [← map_mul]; simp
          rw [this, map_mul, Module.End.mul_apply, hμ z, map_smul, smul_eq_mul] }
    let σ : D →* Module.End ℂ V := ρ.comp (P.π.comp (MonoidHom.inr Z D))
    have hR : Realizes P ρ μ.toHomUnits σ := by
      intro z d v
      rw [hcomm, map_mul, Module.End.mul_apply, hμ]
      rfl
    refine ⟨μ.toHomUnits, σ, ⟨?_, ?_, ⟨inferInstance, ?_⟩, ?_⟩, hR⟩
    · obtain ⟨n, a, b, h⟩ := hQ v₀ l
      exact OMA.P_mo_343502.mem_of_eq _ _ n a (fun i => (b i).val 1) fun z => h z 1
    · intro v l'
      obtain ⟨n, a, b, h⟩ := hQ v l'
      refine OMA.P_mo_343502.mem_of_eq _ _ n b (fun i => (a i).val 1) fun d => ?_
      show l' (ρ (P.π (1, d)) v) = _
      rw [h 1 d]
      simp [mul_comm]
    · intro W hW
      refine hI.2 W fun g v hv => ?_
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hR]
      exact W.smul_mem _ (hW d v hv)
    · intro z d h v
      rw [← hR, h, map_one]; rfl
  · intro χ σ hC
    obtain ⟨hχ, hrat, hirr, hker⟩ := hC
    let ψ : Z × D →* Module.End ℂ V :=
      { toFun := fun p => (χ p.1 : ℂ) • σ p.2
        map_one' := by simp
        map_mul' := by
          intro p q
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul]
          rw [smul_mul_smul_comm] }
    have hwd : ∀ p q, P.π p = P.π q → ψ p = ψ q := by
      intro p q hpq
      have h1 : P.π (p⁻¹ * q) = 1 := by rw [map_mul, map_inv, hpq, inv_mul_cancel]
      have h2 : ψ (p⁻¹ * q) = 1 := by
        ext v
        exact hker _ _ h1 v
      calc ψ p = ψ p * ψ (p⁻¹ * q) := by rw [h2, mul_one]
        _ = ψ q := by rw [← map_mul, mul_inv_cancel_left]
    have hch : ∀ g, P.π (P.onto g).choose = g := fun g => (P.onto g).choose_spec
    let ρ : G →* Module.End ℂ V :=
      { toFun := fun g => ψ (P.onto g).choose
        map_one' := by
          show ψ _ = 1
          rw [hwd _ 1 (by rw [hch, map_one]), map_one]
        map_mul' := by
          intro g h
          show ψ _ = ψ _ * ψ _
          rw [← map_mul]
          exact hwd _ _ (by rw [hch, map_mul, hch, hch]) }
    have hρ : ∀ p, ρ (P.π p) = ψ p := fun p => hwd _ _ (hch _)
    have hR : Realizes P ρ χ σ := by
      intro z d v
      rw [hρ]; rfl
    refine ⟨ρ, ⟨?_, ⟨hirr.1, ?_⟩, hR⟩, ?_⟩
    · intro v l
      refine ⟨1, fun _ => ⟨fun z => (χ z : ℂ), hχ⟩, fun _ => ⟨fun d => l (σ d v), hrat v l⟩, ?_⟩
      intro z d
      rw [hR, map_smul]
      simp
    · intro W hW
      refine hirr.2 W fun d v hv => ?_
      have := hW (P.π (1, d)) v hv
      rw [hR, map_one, Units.val_one, one_smul] at this
      exact this
    · rintro ρ' ⟨_, _, hR'⟩
      ext1 g
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      ext1 v
      rw [hR', hR]
  · intro U _ _ _ ρ τ χ ψ σ δ hI hRρ hRτ e
    have := hI.1
    constructor
    · intro he
      have hχ : χ = ψ := by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have hev : e v ≠ 0 := by simpa using hv
        ext z
        have := he (P.π (z, 1)) v
        rw [hRρ, hRτ, map_one, map_one, Module.End.one_apply, Module.End.one_apply, map_smul] at this
        exact smul_left_injective ℂ hev this
      refine ⟨hχ, fun d v => ?_⟩
      have := he (P.π (1, d)) v
      rw [hRρ, hRτ, map_one, map_one] at this
      simpa using this
    · rintro ⟨rfl, hσ⟩ g v
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hRρ, hRτ, map_smul, hσ]
