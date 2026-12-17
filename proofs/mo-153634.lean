import OMAStatements.S_mo_153634
import Mathlib

namespace OMA.P_mo_153634
open OMA.S_mo_153634

lemma H1 (k : ℤ) (v : ℝ) (h0 : 0 < v) (h1 : v < 1) :
    (0 < (k : ℝ) + v ↔ 0 ≤ k) ∧ (0 ≤ (k : ℝ) + v ↔ 0 ≤ k) ∧ (k : ℝ) + v ≠ 0 := by
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨⟨fun _ => hk, fun _ => by linarith⟩, ⟨fun _ => hk, fun _ => by linarith⟩,
      ne_of_gt (by linarith)⟩
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    exact ⟨⟨fun _ => by linarith, fun _ => by omega⟩, ⟨fun _ => by linarith, fun _ => by omega⟩,
      ne_of_lt (by linarith)⟩

lemma H2 (k : ℤ) (v : ℝ) (h0 : -1 < v) (h1 : v < 0) :
    (0 < (k : ℝ) + v ↔ 1 ≤ k) ∧ (0 ≤ (k : ℝ) + v ↔ 1 ≤ k) ∧ (k : ℝ) + v ≠ 0 := by
  rcases le_or_gt 1 k with hk | hk
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨⟨fun _ => hk, fun _ => by linarith⟩, ⟨fun _ => hk, fun _ => by linarith⟩,
      ne_of_gt (by linarith)⟩
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    exact ⟨⟨fun _ => by linarith, fun _ => by omega⟩, ⟨fun _ => by linarith, fun _ => by omega⟩,
      ne_of_lt (by linarith)⟩

lemma H3 (k : ℤ) :
    (0 < (k : ℝ) + 1 ↔ 0 ≤ k) ∧ (0 ≤ (k : ℝ) + 1 ↔ -1 ≤ k) ∧ ((k : ℝ) + 1 = 0 ↔ k = -1) := by
  have e1 : (0 < (k : ℝ) + 1) ↔ ((-1 : ℤ) : ℝ) < k := by push_cast; constructor <;> intro <;> linarith
  have e2 : (0 ≤ (k : ℝ) + 1) ↔ ((-1 : ℤ) : ℝ) ≤ k := by push_cast; constructor <;> intro <;> linarith
  have e3 : ((k : ℝ) + 1 = 0) ↔ (k : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast; constructor <;> intro <;> linarith
  rw [e1, e2, e3, Int.cast_lt, Int.cast_le, Int.cast_inj]
  omega

lemma H4 (k : ℤ) :
    (0 < (k : ℝ) + -1 ↔ 2 ≤ k) ∧ (0 ≤ (k : ℝ) + -1 ↔ 1 ≤ k) ∧ ((k : ℝ) + -1 = 0 ↔ k = 1) := by
  have e1 : (0 < (k : ℝ) + -1) ↔ ((1 : ℤ) : ℝ) < k := by push_cast; constructor <;> intro <;> linarith
  have e2 : (0 ≤ (k : ℝ) + -1) ↔ ((1 : ℤ) : ℝ) ≤ k := by push_cast; constructor <;> intro <;> linarith
  have e3 : ((k : ℝ) + -1 = 0) ↔ (k : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast; constructor <;> intro <;> linarith
  rw [e1, e2, e3, Int.cast_lt, Int.cast_le, Int.cast_inj]
  omega

variable {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

lemma v_sum (P : RootPairing ι ℝ M N) (x : N) (s : Finset ι) (f : ι → ℕ) :
    P.toLinearMap (∑ j ∈ s, f j • P.root j) x =
      ∑ j ∈ s, (f j : ℝ) * P.toLinearMap (P.root j) x := by
  simp [map_sum, nsmul_eq_mul]

lemma signA (P : RootPairing ι ℝ M N) (b : P.Base) (x : N)
    (hx : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x) (β : ι) :
    (b.IsPos β ∧ 0 < P.toLinearMap (P.root β) x) ∨
      (¬ b.IsPos β ∧ P.toLinearMap (P.root β) x < 0) := by
  obtain ⟨f, _, h | h⟩ := b.exists_root_eq_sum_nat_or_neg β
  · have hne : ∃ j ∈ b.support, f j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply P.ne_zero β
      rw [h]
      exact Finset.sum_eq_zero (fun j hj => by simp [hc j hj])
    obtain ⟨j0, hj0, hfj0⟩ := hne
    have hv : 0 < P.toLinearMap (P.root β) x := by
      rw [h, v_sum]
      apply Finset.sum_pos' (fun j hj => mul_nonneg (Nat.cast_nonneg _) (hx j hj).le)
      exact ⟨j0, hj0, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hfj0) (hx j0 hj0)⟩
    have h' : P.root β = ∑ j ∈ b.support, ((f j : ℤ)) • P.root j := by
      rw [h]; simp only [natCast_zsmul]
    left
    refine ⟨b.isPos_iff'.2 ?_, hv⟩
    rw [RootPairing.Base.height_eq_sum h']
    exact Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)
  · have hne : ∃ j ∈ b.support, f j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply P.ne_zero β
      rw [h, neg_eq_zero]
      exact Finset.sum_eq_zero (fun j hj => by simp [hc j hj])
    obtain ⟨j0, hj0, hfj0⟩ := hne
    have hv : P.toLinearMap (P.root β) x < 0 := by
      rw [h, map_neg, LinearMap.neg_apply, v_sum, neg_lt_zero]
      apply Finset.sum_pos' (fun j hj => mul_nonneg (Nat.cast_nonneg _) (hx j hj).le)
      exact ⟨j0, hj0, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hfj0) (hx j0 hj0)⟩
    have h' : P.root β = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [h]; simp only [neg_smul, Finset.sum_neg_distrib, natCast_zsmul]
    right
    refine ⟨fun hp => ?_, hv⟩
    have := b.isPos_iff.1 hp
    rw [RootPairing.Base.height_eq_sum h'] at this
    have : ∑ j ∈ b.support, (-(f j : ℤ)) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => by simp)
    omega

lemma upperB (P : RootPairing ι ℝ M N) (b : P.Base) (x : N)
    (hx : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x) (θ : ι)
    (hθ : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    (hθx : P.toLinearMap (P.root θ) x = 1) (β : ι) :
    P.toLinearMap (P.root β) x ≤ 1 ∧ (P.toLinearMap (P.root β) x = 1 → β = θ) := by
  obtain ⟨c, hc⟩ := hθ β
  have key : 1 - P.toLinearMap (P.root β) x =
      ∑ j ∈ b.support, (c j : ℝ) * P.toLinearMap (P.root j) x := by
    rw [← hθx, ← LinearMap.sub_apply, ← map_sub, hc]
    simp [map_sum]
  have hnn : ∀ j ∈ b.support, 0 ≤ (c j : ℝ) * P.toLinearMap (P.root j) x :=
    fun j hj => mul_nonneg (Nat.cast_nonneg _) (hx j hj).le
  refine ⟨by linarith [Finset.sum_nonneg hnn], fun h1 => ?_⟩
  rw [h1, sub_self, eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnn] at key
  have hc0 : ∀ j ∈ b.support, (c j : ℝ) = 0 := by
    intro j hj
    rcases mul_eq_zero.1 (key j hj) with h | h
    · exact h
    · exact absurd h (hx j hj).ne'
  have : P.root θ - P.root β = 0 := by
    rw [hc]; exact Finset.sum_eq_zero (fun j hj => by rw [hc0 j hj, zero_smul])
  exact (P.root.injective (sub_eq_zero.1 this)).symm

lemma v_refl_self (P : RootPairing ι ℝ M N) (x : N) (β : ι) :
    P.toLinearMap (P.root (P.reflectionPerm β β)) x = - P.toLinearMap (P.root β) x := by
  rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, LinearMap.neg_apply]

end OMA.P_mo_153634

open OMA.S_mo_153634 OMA.P_mo_153634 in
/-- At the facet point `x₀`, every root pairs into `[-1,1]` with sign given by positivity and
endpoints exactly `±θ`; the affine reflection preserves the evaluation `k + ⟨β,x₀⟩`, so all
descriptions reduce to integer case analysis on `k`. -/
theorem OMA.solution : type_of% @OMA.S_mo_153634.main := by
  intro ι M N _ _ _ _ P _ b θ hθpos hθ x₀ hx hθx
  have hE : ∀ (β : ι) (k : ℤ), affRootEval P x₀ (β, k) = (k : ℝ) + P.toLinearMap (P.root β) x₀ :=
    fun _ _ => rfl
  have hvθ' : P.toLinearMap (P.root (P.reflectionPerm θ θ)) x₀ = -1 := by
    rw [v_refl_self, hθx]
  have hθ'neg : ¬ b.IsPos (P.reflectionPerm θ θ) := by
    intro hp
    rcases signA P b x₀ hx (P.reflectionPerm θ θ) with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · exact h hp
  have hθne : θ ≠ P.reflectionPerm θ θ := fun h => hθ'neg (h ▸ hθpos)
  have lowerB : ∀ β, -1 ≤ P.toLinearMap (P.root β) x₀ ∧
      (P.toLinearMap (P.root β) x₀ = -1 → β = P.reflectionPerm θ θ) := by
    intro β
    have := upperB P b x₀ hx θ hθ hθx (P.reflectionPerm β β)
    rw [v_refl_self] at this
    refine ⟨by linarith [this.1], fun h => ?_⟩
    have h2 := this.2 (by rw [h]; ring)
    apply P.root.injective
    have e1 := P.root_reflectionPerm β β
    have e2 := P.root_reflectionPerm θ θ
    rw [P.reflection_apply_self] at e1 e2
    rw [e2, ← h2, e1, neg_neg]
  have cases : ∀ β, β = θ ∨
      (b.IsPos β ∧ β ≠ P.reflectionPerm θ θ ∧ 0 < P.toLinearMap (P.root β) x₀ ∧
        P.toLinearMap (P.root β) x₀ < 1) ∨
      β = P.reflectionPerm θ θ ∨
      (¬ b.IsPos β ∧ β ≠ P.reflectionPerm θ θ ∧ -1 < P.toLinearMap (P.root β) x₀ ∧
        P.toLinearMap (P.root β) x₀ < 0) := by
    intro β
    have hu := upperB P b x₀ hx θ hθ hθx β
    have hl := lowerB β
    rcases signA P b x₀ hx β with ⟨hp, hpos⟩ | ⟨hp, hneg⟩
    · by_cases hβ : β = θ
      · exact Or.inl hβ
      · exact Or.inr (Or.inl ⟨hp, fun h => hθ'neg (h ▸ hp), hpos,
          lt_of_le_of_ne hu.1 (fun h => hβ (hu.2 h))⟩)
    · by_cases hβ : β = P.reflectionPerm θ θ
      · exact Or.inr (Or.inr (Or.inl hβ))
      · exact Or.inr (Or.inr (Or.inr ⟨hp, hβ,
          lt_of_le_of_ne hl.1 (fun h => hβ (hl.2 h.symm)), hneg⟩))
  have hpc : ∀ i j, (P.pairingIn ℤ i j : ℝ) = P.pairing i j := by
    intro i j; rw [← P.algebraMap_pairingIn ℤ]; simp
  have hvr : ∀ β, P.toLinearMap (P.root (P.reflectionPerm θ β)) x₀ =
      P.toLinearMap (P.root β) x₀ - P.pairing β θ := by
    intro β
    rw [P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, hθx, smul_eq_mul, mul_one]
  have Einv : ∀ γ, affRootEval P x₀ (affineReflection P θ γ) = affRootEval P x₀ γ := by
    rintro ⟨β, k⟩
    simp only [affineReflection, hE]
    push_cast
    rw [hvr, hpc]
    ring
  have hinv : ∀ γ : ι × ℤ, affineReflection P θ (affineReflection P θ γ) = γ := by
    rintro ⟨β, k⟩
    simp only [affineReflection, RootPairing.reflectionPerm_self, Prod.mk.injEq, true_and]
    rw [← P.pairingIn_reflectionPerm ℤ θ β θ, P.pairingIn_reflectionPerm_self_right]
    ring
  have hsα : affineReflection P θ (P.reflectionPerm θ θ, 1) = (θ, -1) := by
    simp only [affineReflection, RootPairing.reflectionPerm_self,
      P.pairingIn_reflectionPerm_self_left, P.pairingIn_same, Prod.mk.injEq, true_and]
    norm_num
  have Eα : affRootEval P x₀ (P.reflectionPerm θ θ, 1) = 0 := by
    rw [hE, hvθ']; push_cast; ring
  have Eθ : affRootEval P x₀ (θ, -1) = 0 := by
    rw [hE, hθx]; push_cast; ring
  have P1 : ∀ γ : ι × ℤ, isPosAffRoot b γ ↔
      0 < affRootEval P x₀ γ ∨ γ = (P.reflectionPerm θ θ, 1) := by
    rintro ⟨β, k⟩
    rcases cases β with rfl | ⟨hp, hne, h0, h1⟩ | rfl | ⟨hp, hne, h0, h1⟩
    · rw [hE, hθx, (H3 k).1]; simp [isPosAffRoot, hθpos, hθne]
    · rw [hE, (H1 k _ h0 h1).1]; simp [isPosAffRoot, hp, hne]
    · rw [hE, hvθ', (H4 k).1]; simp [isPosAffRoot, hθ'neg]; omega
    · rw [hE, (H2 k _ h0 h1).1]; simp [isPosAffRoot, hp, hne]
  have P7 : ∀ γ : ι × ℤ, affRootEval P x₀ γ = 0 ↔
      γ = (P.reflectionPerm θ θ, 1) ∨ γ = (θ, -1) := by
    rintro ⟨β, k⟩
    rcases cases β with rfl | ⟨hp, hne, h0, h1⟩ | rfl | ⟨hp, hne, h0, h1⟩
    · rw [hE, hθx, (H3 k).2.2]; simp [hθne]
    · rw [hE]
      have hβθ : β ≠ θ := fun h => by rw [h, hθx] at h1; linarith
      exact iff_of_false (H1 k _ h0 h1).2.2 (by simp [hne, hβθ])
    · rw [hE, hvθ', (H4 k).2.2]; simp [hθne.symm]
    · rw [hE]
      have hβθ : β ≠ θ := fun h => by rw [h, hθx] at h1; linarith
      exact iff_of_false (H2 k _ h0 h1).2.2 (by simp [hne, hβθ])
  refine ⟨hinv, hsα, ?_, ?_, ?_, ?_, P7, ?_⟩
  · rintro ⟨β, k⟩
    rcases cases β with rfl | ⟨hp, hne, h0, h1⟩ | rfl | ⟨hp, hne, h0, h1⟩
    · rw [hE, hθx, (H3 k).1]; simp [isUnipRadExplicit, hθpos, hθne]
    · rw [hE, (H1 k _ h0 h1).1]; simp [isUnipRadExplicit, hp, hne]
    · rw [hE, hvθ', (H4 k).1]; simp [isUnipRadExplicit, hθ'neg]
    · rw [hE, (H2 k _ h0 h1).1]; simp [isUnipRadExplicit, hp, hne]
  · intro γ
    rw [P1 γ]
    by_cases h : γ = (P.reflectionPerm θ θ, 1)
    · subst h; rw [Eα]; simp
    · simp [h]
  · intro γ
    rw [P1 γ, P1 (affineReflection P θ γ), Einv γ]
    constructor
    · intro h; exact ⟨Or.inl h, Or.inl h⟩
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exfalso
        subst h1
        rw [hsα] at h2
        simp at h2
  · intro γ
    rw [P1 γ, le_iff_lt_or_eq, show (0 = affRootEval P x₀ γ) ↔ _ from eq_comm.trans (P7 γ)]
    tauto
  · intro γ₁ γ₂ β h1 h2 hroot
    have : affRootEval P x₀ (β, γ₁.2 + γ₂.2) = affRootEval P x₀ γ₁ + affRootEval P x₀ γ₂ := by
      rw [hE]
      simp only [affRootEval, hroot, map_add, LinearMap.add_apply]
      push_cast
      ring
    rw [this]
    linarith
