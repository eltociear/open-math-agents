import OMAStatements.S_mo_290682
namespace OMA.P_mo_290682
open OMA.S_mo_290682

theorem closed_limit (S : Set ChowLine) (hS : ChowClosed S) (a b v : Vector)
    (h : ∀ ε : ℂ, ∃ j, minors (fun j => ε * a j + b j) v j ≠ 0)
    (hmem : ∀ ε : ℂ, ε ≠ 0 → lineOf _ v (h ε) ∈ S) : lineOf _ v (h 0) ∈ S := by
  obtain ⟨F, -, hF⟩ := hS
  rw [hF]
  intro f hf
  have hφ : Continuous fun ε : ℂ => MvPolynomial.eval (minors (fun j => ε * a j + b j) v) f :=
    (MvPolynomial.continuous_eval f).comp (by unfold minors; fun_prop)
  have hcl := isClosed_eq hφ (continuous_const (y := (0 : ℂ)))
  have hsub : closure ({0}ᶜ : Set ℂ) ⊆
      {ε : ℂ | MvPolynomial.eval (minors (fun j => ε * a j + b j) v) f = 0} :=
    hcl.closure_subset_iff.mpr (fun ε hε => (hF _ _ (h ε)).mp (hmem ε hε) f hf)
  rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at hsub
  exact hsub (Set.mem_univ 0)

def e0 : Vector := ![1, 0, 0, 0]
def e1 : Vector := ![0, 1, 0, 0]
def e2 : Vector := ![0, 0, 1, 0]
def e3 : Vector := ![0, 0, 0, 1]

theorem hA : ∀ ε : ℂ, ∃ j, minors (fun j => ε * e0 j + e1 j) e2 j ≠ 0 :=
  fun ε => ⟨(1, 2), by simp [minors, e0, e1, e2]⟩

theorem hB : ∀ ε : ℂ, ∃ j, minors (fun j => ε * e1 j + e2 j) e3 j ≠ 0 :=
  fun ε => ⟨(2, 3), by simp [minors, e1, e2, e3]⟩

theorem memA (ε : ℂ) : lineOf _ e2 (hA ε) ∈ intersectionLocus ↔ ε ≠ 0 := by
  show Set.Finite {x : Vector | x ∈ spanPair _ e2 ∧ x 0 = 0 ∧ x 1 = 1} ↔ _
  constructor
  · intro hfin hε
    subst hε
    apply Set.infinite_of_injective_forall_mem (α := ℂ)
      (f := fun β : ℂ => fun j => 1 * (0 * e0 j + e1 j) + β * e2 j) _ _ hfin
    · intro β γ hβγ
      have := congrFun hβγ 2
      simpa [e0, e1, e2] using this
    · intro β
      exact ⟨⟨1, β, rfl⟩, by simp [e0, e1, e2], by simp [e0, e1, e2]⟩
  · intro hε
    refine Set.finite_empty.subset ?_
    rintro x ⟨⟨α, β, rfl⟩, h0, h1⟩
    simp [e0, e1, e2] at h0 h1
    subst h1
    simp at h0
    exact hε h0

theorem memB (ε : ℂ) : lineOf _ e3 (hB ε) ∈ intersectionLocus ↔ ε = 0 := by
  show Set.Finite {x : Vector | x ∈ spanPair _ e3 ∧ x 0 = 0 ∧ x 1 = 1} ↔ _
  constructor
  · intro hfin
    by_contra hε
    apply Set.infinite_of_injective_forall_mem (α := ℂ)
      (f := fun β : ℂ => fun j => ε⁻¹ * (ε * e1 j + e2 j) + β * e3 j) _ _ hfin
    · intro β γ hβγ
      have := congrFun hβγ 3
      simpa [e1, e2, e3] using this
    · intro β
      exact ⟨⟨ε⁻¹, β, rfl⟩, by simp [e1, e2, e3], by simp [e1, e2, e3, hε]⟩
  · intro hε
    subst hε
    refine Set.finite_empty.subset ?_
    rintro x ⟨⟨α, β, rfl⟩, h0, h1⟩
    simp [e1, e2, e3] at h1
end OMA.P_mo_290682

/-- Lines `span(e1 + ε e0, e2)` lie in the locus for `ε ≠ 0` but not at `ε = 0`, and lines
`span(e2 + ε e1, e3)` lie outside it for `ε ≠ 0` but inside at `ε = 0`; Chow-closed sets are
closed under these continuous limits since polynomial evaluation is continuous. -/
theorem OMA.solution : type_of% @OMA.S_mo_290682.main := by
  constructor
  · intro hS
    have := OMA.P_mo_290682.closed_limit _ hS _ _ _ OMA.P_mo_290682.hB
      (fun ε hε => by
        show _ ∉ _
        rw [OMA.P_mo_290682.memB]; exact hε)
    exact this ((OMA.P_mo_290682.memB 0).mpr rfl)
  · intro hS
    have := OMA.P_mo_290682.closed_limit _ hS _ _ _ OMA.P_mo_290682.hA
      (fun ε hε => (OMA.P_mo_290682.memA ε).mpr hε)
    exact (OMA.P_mo_290682.memA 0).mp this rfl
