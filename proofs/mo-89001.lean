import OMAStatements.S_mo_89001
import Mathlib

namespace OMA.P_mo_89001

open OMA.S_mo_89001

variable {k W : Type} [Field k] [AddCommGroup W] [Module k W]
  [DistribMulAction (Equiv.Perm (Fin 3)) W] [SMulCommClass k (Equiv.Perm (Fin 3)) W]

/-- Twisted averaging operator for a weight `ε`. -/
def T (ε : Equiv.Perm (Fin 3) → k) (w : W) : W :=
  (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), ε σ • (σ • w)

/-- The trivial weight. -/
def one' : Equiv.Perm (Fin 3) → k := fun _ => 1

/-- The sign weight. -/
def sg : Equiv.Perm (Fin 3) → k := fun σ => ((Equiv.Perm.sign σ : ℤ) : k)

lemma T_sub (ε : Equiv.Perm (Fin 3) → k) (x y : W) : T ε (x - y) = T ε x - T ε y := by
  unfold T
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  simp only [smul_sub]

lemma T_right (ε : Equiv.Perm (Fin 3) → k) (hε : ∀ σ τ, ε (σ * τ) = ε σ * ε τ)
    (hε2 : ∀ σ, ε σ * ε σ = 1) (τ : Equiv.Perm (Fin 3)) (w : W) :
    T ε (τ • w) = ε τ • T ε w := by
  unfold T
  rw [smul_comm (ε τ)]
  congr 1
  rw [Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => ε τ • ε σ • σ • w)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.coe_mulRight]
  rw [hε, mul_smul σ τ w, ← mul_smul (ε τ), mul_comm (ε τ), mul_assoc, hε2, mul_one]

lemma T_left (ε : Equiv.Perm (Fin 3) → k) (hε : ∀ σ τ, ε (σ * τ) = ε σ * ε τ)
    (hε2 : ∀ σ, ε σ * ε σ = 1) (τ : Equiv.Perm (Fin 3)) (w : W) :
    τ • T ε w = ε τ • T ε w := by
  unfold T
  rw [← smul_comm _ τ, smul_comm (ε τ)]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => ε τ • ε σ • σ • w)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.coe_mulLeft]
  rw [hε, ← smul_comm (ε σ) τ, mul_smul τ σ w, ← mul_smul (ε τ), ← mul_assoc, hε2, one_mul]

lemma T_comp (δ ε : Equiv.Perm (Fin 3) → k) (hε : ∀ σ τ, ε (σ * τ) = ε σ * ε τ)
    (hε2 : ∀ σ, ε σ * ε σ = 1) (w : W) :
    T δ (T ε w) = ((6 : k)⁻¹ * ∑ σ, δ σ * ε σ) • T ε w := by
  have h : ∀ σ : Equiv.Perm (Fin 3), δ σ • σ • T ε w = (δ σ * ε σ) • T ε w := fun σ => by
    rw [T_left ε hε hε2, mul_smul]
  show (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), δ σ • (σ • T ε w) = _
  rw [Finset.sum_congr rfl (fun σ _ => h σ), ← Finset.sum_smul, mul_smul]

lemma one_mul' (σ τ : Equiv.Perm (Fin 3)) : (one' : _ → k) (σ * τ) = one' σ * one' τ := by
  simp [one']

lemma one_sq (σ : Equiv.Perm (Fin 3)) : (one' : _ → k) σ * one' σ = 1 := by simp [one']

lemma sg_mul (σ τ : Equiv.Perm (Fin 3)) : (sg : _ → k) (σ * τ) = sg σ * sg τ := by
  simp [sg]

lemma sg_sq (σ : Equiv.Perm (Fin 3)) : (sg : _ → k) σ * sg σ = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma card6 : (∑ _σ : Equiv.Perm (Fin 3), (1 : k)) = 6 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp [Nat.factorial]

lemma sum11 : (∑ σ : Equiv.Perm (Fin 3), (one' : _ → k) σ * one' σ) = 6 := by
  simp only [one_sq]; exact card6

lemma sum22 : (∑ σ : Equiv.Perm (Fin 3), (sg : _ → k) σ * sg σ) = 6 := by
  simp only [sg_sq]; exact card6

lemma sumsg : (∑ σ : Equiv.Perm (Fin 3), (sg : _ → k) σ) = 0 := by
  have h : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ))) = 0 := by decide
  have h2 := congrArg (Int.cast : ℤ → k) h
  rw [Int.cast_sum, Int.cast_zero] at h2
  exact h2

lemma sum12 : (∑ σ : Equiv.Perm (Fin 3), (one' : _ → k) σ * sg σ) = 0 := by
  simp only [one', one_mul]; exact sumsg

lemma sum21 : (∑ σ : Equiv.Perm (Fin 3), (sg : _ → k) σ * one' σ) = 0 := by
  simp only [one', mul_one]; exact sumsg

lemma SS (h6 : (6 : k) ≠ 0) (w : W) : T (one' : _ → k) (T (one' : _ → k) w) = T (one' : _ → k) w := by
  rw [T_comp _ _ one_mul' one_sq, sum11, inv_mul_cancel₀ h6, one_smul]

lemma AA (h6 : (6 : k) ≠ 0) (w : W) : T (sg : _ → k) (T (sg : _ → k) w) = T (sg : _ → k) w := by
  rw [T_comp _ _ sg_mul sg_sq, sum22, inv_mul_cancel₀ h6, one_smul]

lemma SA (w : W) : T (one' : _ → k) (T (sg : _ → k) w) = 0 := by
  rw [T_comp _ _ sg_mul sg_sq, sum12, mul_zero, zero_smul]

lemma AS (w : W) : T (sg : _ → k) (T (one' : _ → k) w) = 0 := by
  rw [T_comp _ _ one_mul' one_sq, sum21, mul_zero, zero_smul]

end OMA.P_mo_89001

open OMA.S_mo_89001 OMA.P_mo_89001 in
/-- Both projections are twisted averages c Σ ε(σ) σ; reindexing the group sum gives equivariance, and composites reduce to the character sums Σ 1 = 6, Σ sgn = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_89001.main := by
  intro k W _ _ _ _ _ h6
  have hs : ∀ w : W, symProj k W w = T (one' : _ → k) w := fun w => by
    simp [symProj, T, one']
  have ha : ∀ w : W, altProj k W w = T (sg : _ → k) w := fun w => rfl
  have hc : ∀ w : W, compProj k W w = w - T (one' : _ → k) w - T (sg : _ → k) w := fun w => by
    rw [← hs, ← ha]; rfl
  have ss := SS (W := W) h6
  have aa := AA (W := W) h6
  have sa := SA (k := k) (W := W)
  have as' := AS (k := k) (W := W)
  simp only [hc, hs, ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; abel
  · exact ss
  · exact aa
  · intro w
    simp only [T_sub, ss, aa, sa, as']
    abel
  · intro w; exact ⟨sa w, as' w⟩
  · intro w
    simp only [T_sub, ss, sa, as']
    constructor <;> abel
  · intro w
    simp only [T_sub, aa, sa, as']
    constructor <;> abel
  · intro σ w
    refine ⟨?_, ?_, ?_⟩
    · rw [T_left _ one_mul' one_sq]; simp [one']
    · rw [T_left _ sg_mul sg_sq]; rfl
    · rw [smul_sub, smul_sub, T_left _ one_mul' one_sq, T_left _ sg_mul sg_sq,
        T_right _ one_mul' one_sq, T_right _ sg_mul sg_sq]
