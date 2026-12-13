import OMAStatements.S_mo_415269
import Mathlib

namespace OMA.P_mo_415269
open OMA.S_mo_415269

variable {G : Type} [Group G] {H : Subgroup G} {k : Type} [Field k] {χ : H →* k}

lemma rel_out (x : G) :
    ∃ h : H, (h : G) * (Quotient.mk (rightCosetSetoid G H) x).out = x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (rightCosetSetoid G H) x))

omit [Field k] in
lemma out_inv (F : G → k) (hF : ∀ (h : H) (x : G), F ((h : G) * x) = F x) (x : G) :
    F (Quotient.mk (rightCosetSetoid G H) x).out = F x := by
  obtain ⟨h, hh⟩ := rel_out (H := H) x
  have e : F x = F ((h : G) * (Quotient.mk (rightCosetSetoid G H) x).out) := by rw [hh]
  rw [e, hF]

open scoped Classical in
noncomputable def deltaFun (χ : H →* k) (x0 : G) : G → k :=
  fun x => if hx : x * x0⁻¹ ∈ H then χ ⟨x * x0⁻¹, hx⟩ else 0

open scoped Classical in
lemma deltaFun_mem (x0 : G) (h : H) (x : G) :
    deltaFun χ x0 ((h : G) * x) = χ h * deltaFun χ x0 x := by
  unfold deltaFun
  by_cases hx : x * x0⁻¹ ∈ H
  · have hx' : (h : G) * x * x0⁻¹ ∈ H := by
      rw [mul_assoc]
      exact H.mul_mem h.2 hx
    rw [dif_pos hx, dif_pos hx', ← map_mul]
    congr 1
    apply Subtype.ext
    simp [mul_assoc]
  · have hx' : ¬ (h : G) * x * x0⁻¹ ∈ H := by
      intro hc
      apply hx
      have h3 := H.mul_mem (H.inv_mem h.2) hc
      simpa [mul_assoc] using h3
    rw [dif_neg hx, dif_neg hx', mul_zero]

noncomputable def delta (χ : H →* k) (x0 : G) : IndRep G H k χ :=
  ⟨deltaFun χ x0, deltaFun_mem x0⟩

variable [Fintype (Quotient (rightCosetSetoid G H))]

noncomputable def pair (f₁ : IndRep G H k χ) : IndRep G H k χ →ₗ[k] k where
  toFun f₂ := ∑ c : Quotient (rightCosetSetoid G H), f₁.1 c.out * f₂.1 c.out
  map_add' a b := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [Finset.mul_sum, mul_left_comm]

noncomputable def E : IndRep G H k χ →ₗ[k] (IndRep G H k χ →ₗ[k] k) where
  toFun := pair
  map_add' a b := by
    ext f
    simp [pair, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext f
    simp [pair, Finset.mul_sum, mul_assoc]

lemma fin_dim : FiniteDimensional k (IndRep G H k χ) := by
  let ev : IndRep G H k χ →ₗ[k] (Quotient (rightCosetSetoid G H) → k) :=
    { toFun := fun f c => f.1 c.out
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  apply FiniteDimensional.of_injective ev
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  funext x
  obtain ⟨h, hh⟩ := rel_out (H := H) x
  have h0 : f.1 (Quotient.mk (rightCosetSetoid G H) x).out = 0 := congrFun hf _
  show f.1 x = 0
  rw [← hh, f.2 h, h0, mul_zero]

lemma pair_delta (hquad : ∀ h : H, χ h * χ h = 1) (f : IndRep G H k χ) (x0 : G) :
    pair f (delta χ x0) = f.1 x0 := by
  show ∑ c : Quotient (rightCosetSetoid G H), f.1 c.out * deltaFun χ x0 c.out = f.1 x0
  rw [Finset.sum_eq_single (Quotient.mk (rightCosetSetoid G H) x0)]
  · have h1 := out_inv (H := H) (fun x => f.1 x * deltaFun χ x0 x) (fun h x => by
      show f.1 ((h : G) * x) * deltaFun χ x0 ((h : G) * x) = f.1 x * deltaFun χ x0 x
      rw [f.2 h x, deltaFun_mem]
      linear_combination (f.1 x * deltaFun χ x0 x) * hquad h) x0
    have h2 : deltaFun χ x0 x0 = 1 := by
      unfold deltaFun
      have hm : x0 * x0⁻¹ ∈ H := by
        rw [mul_inv_cancel]
        exact H.one_mem
      rw [dif_pos hm]
      have e : (⟨x0 * x0⁻¹, hm⟩ : H) = 1 := Subtype.ext (mul_inv_cancel x0)
      rw [e, map_one]
    have h3 : f.1 (Quotient.mk (rightCosetSetoid G H) x0).out *
        deltaFun χ x0 (Quotient.mk (rightCosetSetoid G H) x0).out = f.1 x0 * deltaFun χ x0 x0 := h1
    rw [h3, h2, mul_one]
  · intro c _ hc
    have h0 : deltaFun χ x0 c.out = 0 := by
      unfold deltaFun
      rw [dif_neg]
      intro hmem
      apply hc
      exact (Quotient.out_eq c).symm.trans
        (Quotient.sound ⟨⟨(c.out * x0⁻¹)⁻¹, H.inv_mem hmem⟩, by simp⟩)
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma E_inj (hquad : ∀ h : H, χ h * χ h = 1) :
    Function.Injective (E : IndRep G H k χ →ₗ[k] (IndRep G H k χ →ₗ[k] k)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  funext x0
  have h1 : pair f (delta χ x0) = 0 := by
    have h2 : E f (delta χ x0) = (0 : IndRep G H k χ →ₗ[k] k) (delta χ x0) := by rw [hf]
    exact h2
  rw [pair_delta hquad] at h1
  exact h1

lemma E_inv (hquad : ∀ h : H, χ h * χ h = 1) (g : G) (f₁ f₂ : IndRep G H k χ) :
    E (rightAct g f₁) f₂ = E f₁ (rightAct g⁻¹ f₂) := by
  show ∑ c : Quotient (rightCosetSetoid G H), f₁.1 (c.out * g) * f₂.1 c.out =
    ∑ c : Quotient (rightCosetSetoid G H), f₁.1 c.out * f₂.1 (c.out * g⁻¹)
  have hF : ∀ (h : H) (x : G), (fun x => f₁.1 x * f₂.1 (x * g⁻¹)) ((h : G) * x) =
      (fun x => f₁.1 x * f₂.1 (x * g⁻¹)) x := by
    intro h x
    show f₁.1 ((h : G) * x) * f₂.1 ((h : G) * x * g⁻¹) = f₁.1 x * f₂.1 (x * g⁻¹)
    rw [mul_assoc (h : G) x g⁻¹, f₁.2 h x, f₂.2 h (x * g⁻¹)]
    linear_combination (f₁.1 x * f₂.1 (x * g⁻¹)) * hquad h
  have hρ : Function.Bijective (fun c : Quotient (rightCosetSetoid G H) =>
      Quotient.mk (rightCosetSetoid G H) (c.out * g)) := by
    apply Finite.injective_iff_bijective.1
    intro c c' hcc
    obtain ⟨h, hh⟩ := Quotient.exact hcc
    have hrel : ∃ h' : H, (h' : G) * c.out = c'.out := ⟨h, by
      have h4 := congrArg (· * g⁻¹) hh
      simpa [mul_assoc] using h4⟩
    exact (Quotient.out_eq c).symm.trans
      ((Quotient.sound (s := rightCosetSetoid G H) hrel).trans (Quotient.out_eq c'))
  have h1 := hρ.sum_comp (fun c : Quotient (rightCosetSetoid G H) =>
    f₁.1 c.out * f₂.1 (c.out * g⁻¹))
  refine Eq.trans ?_ h1
  apply Finset.sum_congr rfl
  intro c _
  have h2 := out_inv (H := H) (fun x => f₁.1 x * f₂.1 (x * g⁻¹)) hF (c.out * g)
  simp only [mul_inv_cancel_right] at h2
  exact h2.symm

end OMA.P_mo_415269

open OMA.S_mo_415269 OMA.P_mo_415269 in
/-- Pair two induced functions by summing their product over coset representatives; the pairing is invariant by reindexing cosets, injective by testing against coset delta functions, and hence bijective onto the dual by dimension count. -/
theorem OMA.solution : type_of% @OMA.S_mo_415269.main := by
  intro G _ H _ k _ χ hquad
  have hinj := E_inj (χ := χ) hquad
  have hfd : FiniteDimensional k (IndRep G H k χ) := fin_dim
  have hsurj : Function.Surjective (E : IndRep G H k χ →ₗ[k] (IndRep G H k χ →ₗ[k] k)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj
  exact ⟨LinearEquiv.ofBijective E ⟨hinj, hsurj⟩, fun g f₁ f₂ => E_inv hquad g f₁ f₂⟩
