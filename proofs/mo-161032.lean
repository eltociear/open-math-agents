import OMAStatements.S_mo_161032
import Mathlib

open OMA.S_mo_161032 in
/-- Standard frame correspondences: each schema is tested on the valuation given by the successors (or predecessors) of a fixed world, and the converse directions are direct. -/
theorem OMA.solution : type_of% @OMA.S_mo_161032.main := by
  intro T D R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α t
    exact ⟨⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩,
      ⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩⟩
  · constructor
    · intro h t
      obtain ⟨s, hs, -⟩ := h (fun _ => True) t (fun _ _ => trivial)
      exact ⟨s, hs⟩
    · intro h φ t hG
      obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, hG s hs⟩
  · constructor
    · intro h t
      obtain ⟨s, hs, -⟩ := h (fun _ => True) t (fun _ _ => trivial)
      exact ⟨s, hs⟩
    · intro h φ t hH
      obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, hH s hs⟩
  · constructor
    · intro h t₁ t₂ t₃ h12 h23
      exact h (fun s => R t₁ s) t₁ (fun s hs => hs) t₂ h12 t₃ h23
    · intro h φ t hG s hs u hu
      exact hG u (h t s u hs hu)
  · constructor
    · intro h t₁ t₂ t₃ h12 h23
      exact h (fun s => R s t₃) t₃ (fun s hs => hs) t₂ h23 t₁ h12
    · intro h φ t hH s hs u hu
      exact hH u (h u s t hu hs)
  · constructor
    · intro h t t₁ t₂ h1 h2
      obtain ⟨t₃, h23, h13⟩ := h (fun s => R t₁ s) t ⟨t₁, h1, fun s hs => hs⟩ t₂ h2
      exact ⟨t₃, h13, h23⟩
    · intro h φ t hFG s₂ hs₂
      obtain ⟨s₁, hs₁, hG⟩ := hFG
      obtain ⟨t₃, h13, h23⟩ := h t s₁ s₂ hs₁ hs₂
      exact ⟨t₃, h23, hG t₃ h13⟩
  · constructor
    · intro h t t₁ t₂ h1 h2
      obtain ⟨t₃, h32, h31⟩ := h (fun s => R s t₁) t ⟨t₁, h1, fun s hs => hs⟩ t₂ h2
      exact ⟨t₃, h31, h32⟩
    · intro h φ t hPH s₂ hs₂
      obtain ⟨s₁, hs₁, hH⟩ := hPH
      obtain ⟨t₃, h31, h32⟩ := h t s₁ s₂ hs₁ hs₂
      exact ⟨t₃, h32, hH t₃ h31⟩
