import OMAStatements.S_mo_415440
import Mathlib

/-- Abelianization is the quotient by the commutator subgroup; exactness gives the kernel statements; the five lemma is the usual diagram chase, valid for arbitrary groups. -/
theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    have hiff : commutator P = ⊤ ↔ Subsingleton (Abelianization P) := by
      constructor
      · intro h
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        apply QuotientGroup.eq.2
        rw [h]
        exact Subgroup.mem_top _
      · intro h
        rw [eq_top_iff]
        intro x _
        have : (QuotientGroup.mk x : P ⧸ commutator P) = QuotientGroup.mk 1 :=
          @Subsingleton.elim _ h _ _
        have h' := QuotientGroup.eq.1 this
        simpa using inv_mem h'
    refine ⟨hiff, ?_⟩
    intro h A _ φ
    ext x
    have hx : x ∈ commutator P := by rw [h]; exact Subgroup.mem_top _
    exact Abelianization.commutator_subset_ker φ hx
  · intro P G Q H _ _ _ _ i q hiq α
    ext p
    have : i p ∈ q.ker := by rw [← hiq]; exact ⟨p, rfl⟩
    simp [MonoidHom.mem_ker.1 this]
  · intro P G Q _ _ _ i q hi hiq
    exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hiq)⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε
      e1 e2 e3 e4 e5 e6 c1 c2 c3 c4 hα hβ hδ hε
    have c1' : ∀ a, β (f₁ a) = f₂ (α a) := fun a => DFunLike.congr_fun c1 a
    have c2' : ∀ b, γ (g₁ b) = g₂ (β b) := fun b => DFunLike.congr_fun c2 b
    have c3' : ∀ c, δ (h₁ c) = h₂ (γ c) := fun c => DFunLike.congr_fun c3 c
    have c4' : ∀ d, ε (k₁ d) = k₂ (δ d) := fun d => DFunLike.congr_fun c4 d
    have x1 : ∀ b, g₁ b = 1 → ∃ a, f₁ a = b := fun b hb => by
      have : b ∈ f₁.range := by rw [e1]; exact hb
      exact this
    have x2 : ∀ c, h₁ c = 1 → ∃ b, g₁ b = c := fun c hc => by
      have : c ∈ g₁.range := by rw [e2]; exact hc
      exact this
    have x3 : ∀ d, k₁ d = 1 → ∃ c, h₁ c = d := fun d hd => by
      have : d ∈ h₁.range := by rw [e3]; exact hd
      exact this
    have y1 : ∀ b, g₂ b = 1 → ∃ a, f₂ a = b := fun b hb => by
      have : b ∈ f₂.range := by rw [e4]; exact hb
      exact this
    have y2 : ∀ c, h₂ c = 1 → ∃ b, g₂ b = c := fun c hc => by
      have : c ∈ g₂.range := by rw [e5]; exact hc
      exact this
    have z1 : ∀ a, g₁ (f₁ a) = 1 := fun a => by
      have : f₁ a ∈ g₁.ker := by rw [← e1]; exact ⟨a, rfl⟩
      exact this
    have z3 : ∀ c, k₂ (h₂ c) = 1 := fun c => by
      have : h₂ c ∈ k₂.ker := by rw [← e6]; exact ⟨c, rfl⟩
      exact this
    constructor
    · rw [injective_iff_map_eq_one]
      intro c hc
      have hd : h₁ c = 1 := by
        apply hδ.1
        rw [c3', hc, map_one, map_one]
      obtain ⟨b, rfl⟩ := x2 c hd
      have hb : g₂ (β b) = 1 := by rw [← c2', hc]
      obtain ⟨a₂, ha₂⟩ := y1 _ hb
      obtain ⟨a, rfl⟩ := hα a₂
      have : b = f₁ a := by
        apply hβ.1
        rw [c1', ha₂]
      rw [this, z1]
    · intro c₂
      obtain ⟨d₁, hd₁⟩ := hδ.2 (h₂ c₂)
      have hk : k₁ d₁ = 1 := by
        apply hε
        rw [c4', hd₁, z3, map_one]
      obtain ⟨c₁, rfl⟩ := x3 d₁ hk
      have hh : h₂ ((γ c₁)⁻¹ * c₂) = 1 := by
        rw [map_mul, map_inv, ← c3', hd₁, inv_mul_cancel]
      obtain ⟨b₂, hb₂⟩ := y2 _ hh
      obtain ⟨b₁, rfl⟩ := hβ.2 b₂
      refine ⟨c₁ * g₁ b₁, ?_⟩
      rw [map_mul, c2', hb₂, mul_inv_cancel_left]
