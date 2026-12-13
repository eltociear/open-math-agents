import OMAStatements.S_mo_496110
import Mathlib

namespace OMA.P_mo_496110

open OMA.S_mo_496110

theorem part1 (K W Φ X : Type) [CommRing K] [Group W] [DecidableEq Φ]
    [MulAction W Φ] [MulAction W X]
    (l : W → ℕ) (N : W → Finset Φ) (c : Φ → X → K)
    (T : W → (X → K) → (X → K))
    (hN : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
      Disjoint (N w₂) ((N w₁).image (fun α => w₂⁻¹ • α)) ∧
      N (w₁ * w₂) = N w₂ ∪ (N w₁).image (fun α => w₂⁻¹ • α))
    (hc : ∀ (w : W) (α : Φ) (χ : X), c (w • α) (w • χ) = c α χ)
    (hT : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
      ∀ f : X → K, T (w₁ * w₂) f = T w₁ (T w₂ f))
    (hm : ∀ (w : W) (m f : X → K) (χ : X),
      m χ * T w f χ = T w (fun ψ => m (w • ψ) * f ψ) χ)
    (w₁ w₂ : W) (h : l (w₁ * w₂) = l w₁ + l w₂) (f : X → K) :
    normOp N c T (w₁ * w₂) f = normOp N c T w₁ (normOp N c T w₂ f) := by
  obtain ⟨hd, hu⟩ := hN w₁ w₂ h
  show T (w₁ * w₂) (fun χ => (∏ α ∈ N (w₁ * w₂), c α χ) * f χ) =
    T w₁ (fun χ => (∏ α ∈ N w₁, c α χ) * T w₂ (fun χ => (∏ α ∈ N w₂, c α χ) * f χ) χ)
  have e1 : (fun χ => (∏ α ∈ N w₁, c α χ) * T w₂ (fun χ => (∏ α ∈ N w₂, c α χ) * f χ) χ)
      = T w₂ (fun ψ => (∏ α ∈ N w₁, c α (w₂ • ψ)) * ((∏ α ∈ N w₂, c α ψ) * f ψ)) := by
    funext χ
    exact hm w₂ (fun χ => ∏ α ∈ N w₁, c α χ) _ χ
  rw [e1, ← hT w₁ w₂ h]
  congr 1
  funext χ
  have e2 : ∀ α ∈ N w₁, c (w₂⁻¹ • α) χ = c α (w₂ • χ) := by
    intro α _
    rw [← hc w₂ (w₂⁻¹ • α) χ, smul_inv_smul]
  have e3 : ∏ α ∈ (N w₁).image (fun α => w₂⁻¹ • α), c α χ = ∏ α ∈ N w₁, c (w₂⁻¹ • α) χ := by
    refine Finset.prod_image ?_
    intro a _ b _ hab
    exact (MulAction.injective w₂⁻¹) hab
  rw [hu, Finset.prod_union hd, e3, Finset.prod_congr rfl e2]
  ring

theorem part2 (K W Φ X : Type) [CommRing K] [Group W] [DecidableEq Φ]
    [MulAction W Φ] [MulAction W X]
    (l : W → ℕ) (S : Set W) (N : W → Finset Φ) (c : Φ → X → K)
    (T : W → (X → K) → (X → K))
    (h0 : ∀ w : W, l w = 0 → w = 1)
    (hS : ∀ s ∈ S, l s = 1)
    (hdec : ∀ w : W, 0 < l w → ∃ s ∈ S, ∃ w' : W, w = s * w' ∧ l w = 1 + l w')
    (hN1 : N 1 = ∅)
    (hT1 : ∀ f : X → K, T 1 f = f)
    (p1 : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
      ∀ f : X → K, normOp N c T (w₁ * w₂) f = normOp N c T w₁ (normOp N c T w₂ f))
    (F : W → (X → K) → (X → K))
    (hF1 : ∀ f : X → K, F 1 f = f)
    (hFm : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ → ∀ f : X → K, F (w₁ * w₂) f = F w₁ (F w₂ f))
    (hFS : ∀ s ∈ S, ∀ f : X → K, F s f = normOp N c T s f) :
    ∀ (n : ℕ) (w : W), l w = n → ∀ f : X → K, F w f = normOp N c T w f := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih w hw f
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hw1 : w = 1 := h0 w (hw.trans hn)
    rw [hw1, hF1]
    show f = T 1 (fun χ => (∏ α ∈ N 1, c α χ) * f χ)
    rw [hT1, hN1]
    funext χ
    rw [Finset.prod_empty, one_mul]
  · obtain ⟨s, hs, w', hww, hl⟩ := hdec w (by omega)
    have hl' : l (s * w') = l s + l w' := by rw [← hww, hl, hS s hs]
    have hlt : l w' < n := by omega
    rw [hww, hFm s w' hl' f, p1 s w' hl' f, ih (l w') hlt w' rfl f]
    exact hFS s hs _

end OMA.P_mo_496110

/-- push the product through `T w₂` with the twisted-linearity rule and split the product over `N (w₁ w₂)`; uniqueness by induction on length -/
theorem OMA.solution : type_of% @OMA.S_mo_496110.main := by
  intro K W Φ X _ _ _ _ _ l S N c T h0 hS hdec hN1 hN hc hT1 hT hm
  have p1 : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ → ∀ f : X → K,
      OMA.S_mo_496110.normOp N c T (w₁ * w₂) f =
        OMA.S_mo_496110.normOp N c T w₁ (OMA.S_mo_496110.normOp N c T w₂ f) :=
    fun w₁ w₂ h f => OMA.P_mo_496110.part1 K W Φ X l N c T hN hc hT hm w₁ w₂ h f
  exact ⟨p1, fun F hF1 hFm hFS w f =>
    OMA.P_mo_496110.part2 K W Φ X l S N c T h0 hS hdec hN1 hT1 p1 F hF1 hFm hFS (l w) w rfl f⟩
