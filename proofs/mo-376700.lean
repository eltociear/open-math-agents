import OMAStatements.S_mo_376700
namespace OMA.P_mo_376700
open OMA.S_mo_376700

theorem line_eq {r : ℕ} {L : Submodule ℂ (V r)} (hL : L ∈ lines r) {w : V r} (hw : w ∈ L)
    (hw0 : w ≠ 0) : L = Submodule.span ℂ {w} := by
  obtain ⟨v, _, rfl⟩ := hL
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : c ≠ 0 := by rintro rfl; simp at hw0
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

theorem pi_nt (ι : Type) : Nontrivial (ι → ℂ) ↔ Nonempty ι := by
  constructor
  · intro h
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨f, g, hfg⟩ := h
    exact hfg (funext fun i => isEmptyElim i)
  · intro h; infer_instance

theorem dual_nt (ι : Type) : Nontrivial (Module.Dual ℂ (ι → ℂ)) ↔ Nonempty ι := by
  constructor
  · intro h
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨f, hf⟩ := exists_ne (0 : Module.Dual ℂ (ι → ℂ))
    apply hf
    apply LinearMap.ext; intro x
    have : x = 0 := funext fun i => isEmptyElim i
    simp [this]
  · rintro ⟨i⟩
    refine ⟨⟨LinearMap.proj i, 0, fun h => ?_⟩⟩
    have := LinearMap.congr_fun h (fun _ => 1)
    simp at this

theorem stalk_iff (r s : ℕ) (j : ℤ) : Nontrivial (stalk r s j) ↔
    ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
  refine (pi_nt _).trans ?_
  constructor
  · rintro ⟨⟨⟨i, hi⟩, h⟩⟩
    exact ⟨i, by omega, by simp at h; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨⟨i, by omega⟩, by simp⟩⟩

theorem costalk_iff (r s : ℕ) (j : ℤ) : Nontrivial (costalk r s j) ↔
    ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
  refine (dual_nt _).trans ?_
  constructor
  · rintro ⟨⟨⟨i, hi⟩, h⟩⟩
    exact ⟨i, by omega, by simp at h; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨⟨i, by omega⟩, by simp⟩⟩

end OMA.P_mo_376700

/-- Direct verification: lines through a nonzero vector are unique, and stalk/costalk degrees come from the cell index set. -/
theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hrs
  refine ⟨?_, ?_, by omega, OMA.P_mo_376700.stalk_iff r s, OMA.P_mo_376700.costalk_iff r s, ?_⟩
  · ext L
    simp [OMA.S_mo_376700.fibre]
  · intro A hA ⟨L0, hL0⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hA
    refine ⟨L0, hL0, fun L hL => ?_⟩
    rw [OMA.P_mo_376700.line_eq hL.1 (hL.2 i) hi, OMA.P_mo_376700.line_eq hL0.1 (hL0.2 i) hi]
  · intro k
    constructor
    · by_cases hk : k = -((r : ℤ)+s+1)
      · exact ⟨2 - ((r : ℤ)+s+1), by omega, (OMA.P_mo_376700.stalk_iff r s _).2 ⟨1, hr, by ring⟩⟩
      · exact ⟨-((r : ℤ)+s+1), fun h => hk h.symm, (OMA.P_mo_376700.stalk_iff r s _).2 ⟨0, by omega, by ring⟩⟩
    · by_cases hk : k = ((r : ℤ)+s+1)
      · exact ⟨((r : ℤ)+s+1) - 2, by omega, (OMA.P_mo_376700.costalk_iff r s _).2 ⟨1, hr, by ring⟩⟩
      · exact ⟨((r : ℤ)+s+1), fun h => hk h.symm, (OMA.P_mo_376700.costalk_iff r s _).2 ⟨0, by omega, by ring⟩⟩
