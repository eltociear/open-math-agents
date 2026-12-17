import OMAStatements.S_mo_290654
import Mathlib

namespace OMA.P_mo_290654
open OMA.S_mo_290654 Polynomial

lemma ratPow_eq (x : Rat) (n : Nat) : ratPow x n = x ^ n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => simp [ratPow, ih, pow_succ]

lemma ratSum_eq (l : List Rat) : ratSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ratSum, ih]

lemma ratProd_eq (l : List Rat) : ratProd l = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ratProd, ih]

lemma inj : Function.Injective (fun g : Nat => (2:ℚ) * (2⁻¹) ^ g) := by
  intro a b h
  simp only at h
  have h2 : ((2:ℚ)⁻¹) ^ a = (2⁻¹) ^ b := by linarith
  exact pow_right_injective₀ (by norm_num) (by norm_num) h2

lemma genus_w (k g : Nat) :
    frobGenus (List.replicate k 1 ++ [2]) g = (k:ℚ) + 2 * (2⁻¹) ^ g := by
  simp [frobGenus, ratSum_eq, ratPow_eq, List.map_replicate, List.sum_replicate]

lemma surf_w (k : Nat) (M : List Nat) :
    frobSurface (List.replicate k 1 ++ [2]) M =
      ((((M : Multiset Nat).map (fun g => -((2:ℚ) * (2⁻¹) ^ g))).map
        (fun a => X - C a)).prod).eval (k:ℚ) := by
  rw [frobSurface, ratProd_eq, Multiset.map_map, Polynomial.eval_multiset_prod,
    Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, sub_neg_eq_add]
  rw [Multiset.map_coe, Multiset.prod_coe]
  congr 1
  apply List.map_congr_left
  intro g _
  rw [genus_w]

end OMA.P_mo_290654

open OMA.S_mo_290654 OMA.P_mo_290654 Polynomial in
/-- weights [2] are injective; [0,2] and [1,1] both give 1; weights 1^k,2 turn invariants into
polynomials in k whose roots recover the multiset of genera. -/
theorem OMA.solution : type_of% @OMA.S_mo_290654.main := by
  refine ⟨⟨2, by norm_num, ?_⟩, ?_, ?_⟩
  · intro g₁ g₂ h
    apply inj
    simpa [frobGenus, ratSum_eq, ratPow_eq] using h
  · intro θ hθ
    simp [frobSurface, frobGenus, ratProd_eq, ratSum_eq, ratPow_eq]
    field_simp
  · intro M₁ M₂ h g
    have hp : ((((M₁ : Multiset Nat).map (fun g => -((2:ℚ) * (2⁻¹) ^ g))).map
        (fun a => X - C a)).prod) =
        ((((M₂ : Multiset Nat).map (fun g => -((2:ℚ) * (2⁻¹) ^ g))).map
        (fun a => X - C a)).prod) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_of_injective_forall_mem (f := fun k : Nat => (k:ℚ))
        Nat.cast_injective
      intro k
      simp only [Set.mem_ofPred_eq]
      rw [← surf_w, ← surf_w]
      apply h
      intro θ hθ
      simp at hθ
      rcases hθ with ⟨_, rfl⟩ | rfl <;> norm_num
    have hr := congrArg Polynomial.roots hp
    rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
    have hinj : Function.Injective (fun g : Nat => -((2:ℚ) * (2⁻¹) ^ g)) := by
      intro a b hab
      exact inj (neg_injective hab)
    have := Multiset.map_injective hinj hr
    have := congrArg (Multiset.count g) this
    simpa using this
