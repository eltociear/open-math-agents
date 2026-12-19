import OMAStatements.S_mo_245146
import Mathlib
open Submodule Topology

/-- Cover G by finitely many sets {g | ρ g x ∈ ρ h x + L} for each generator x; M = span of generators and these finitely many translates is open, FG and ρ-stable. -/
theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  classical
  intro G R V _ _ _ _ _ _ _ _ ρ h1 hmul hcont L hL hLo
  obtain ⟨s, rfl⟩ := hL
  have hU : ∀ x : V, ∀ h : G, {g | ρ g x - ρ h x ∈ span R (s : Set V)} ∈ 𝓝 h := by
    intro x h
    have : IsOpen {g | ρ g x - ρ h x ∈ (span R (s : Set V) : Set V)} :=
      hLo.preimage ((hcont x).sub continuous_const)
    exact this.mem_nhds (by simp)
  choose t ht using fun x => CompactSpace.elim_nhds_subcover _ (hU x)
  set S : Finset V := s ∪ s.biUnion (fun x => (t x).image (fun h => ρ h x)) with hS
  set M := span R (S : Set V) with hM
  have hsS : span R (s : Set V) ≤ M := span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have key1 : ∀ x ∈ s, ∀ g, ρ g x ∈ M := by
    intro x hx g
    have : g ∈ ⋃ h ∈ t x, {g | ρ g x - ρ h x ∈ span R (s : Set V)} := by rw [ht x]; trivial
    simp only [Set.mem_iUnion] at this
    obtain ⟨h, hh, hg⟩ := this
    have e : ρ g x = ρ h x + (ρ g x - ρ h x) := by abel
    rw [e]
    refine M.add_mem (subset_span ?_) (hsS hg)
    rw [Finset.mem_coe, Finset.mem_union]
    right
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
  have key : ∀ g, ∀ y ∈ M, ρ g y ∈ M := by
    intro g
    have : M ≤ M.comap (ρ g) := by
      rw [hM, span_le]
      intro y hy
      rw [Finset.mem_coe, Finset.mem_union] at hy
      rcases hy with hy | hy
      · exact key1 y hy g
      · obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        show ρ g (ρ h x) ∈ M
        rw [← hmul]; exact key1 x hx _
    exact fun y hy => this hy
  refine ⟨M, hsS, ⟨S, rfl⟩, Submodule.isOpen_mono hsS hLo, fun g x => ⟨fun hx => ?_, key g x⟩⟩
  have := key g⁻¹ _ hx
  rwa [← hmul, inv_mul_cancel, h1] at this
