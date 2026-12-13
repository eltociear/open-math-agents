import OMAStatements.S_mo_247677
import Mathlib

namespace OMA.P_mo_247677

open OMA.S_mo_247677

theorem refl_apply {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (c : V) (γ : V →ₗ[K] K) (ζ : K) (w : V) :
    pseudoRefl c γ ζ w = w - (1 - ζ) • (γ w • c) := rfl

theorem refl_pow {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (r : V) (α : V →ₗ[K] K) (ζ : K) (hα : α r = 1) (k : ℕ) (v : V) :
    (pseudoRefl r α ζ ^ k) v = v - (1 - ζ ^ k) • (α v • r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, refl_apply]
    simp only [map_sub, map_smul, hα, smul_eq_mul, mul_one]
    rw [pow_succ]
    module

theorem braid {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (a b : V) (α β : V →ₗ[K] K) (ζ p q : K) (ha : α a = 1) (hb : β b = 1)
    (hp : α b = p) (hq : β a = q) (h : (1 - ζ) ^ 2 * p * q = -ζ) :
    pseudoRefl a α ζ ∘ₗ pseudoRefl b β ζ ∘ₗ pseudoRefl a α ζ =
      pseudoRefl b β ζ ∘ₗ pseudoRefl a α ζ ∘ₗ pseudoRefl b β ζ := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, refl_apply, map_sub, map_smul, ha, hb, hp, hq, smul_eq_mul,
    mul_one]
  generalize α v = x
  generalize β v = y
  have h0 : ζ + (1 - ζ) ^ 2 * p * q = 0 := by rw [h]; ring
  rw [← sub_eq_zero]
  calc _ = ((1 - ζ) * (ζ + (1 - ζ) ^ 2 * p * q)) • (y • b - x • a) := by module
    _ = 0 := by rw [h0]; simp

theorem commute {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (a b : V) (α β : V →ₗ[K] K) (ζ : K) (hp : α b = 0) (hq : β a = 0) :
    pseudoRefl a α ζ ∘ₗ pseudoRefl b β ζ = pseudoRefl b β ζ ∘ₗ pseudoRefl a α ζ := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, refl_apply, map_sub, map_smul, hp, hq, smul_eq_mul,
    mul_zero, zero_smul, smul_zero, sub_zero]
  module

theorem cor_self {K : Type} [Field K] (r : ℕ) (ζ : K) (j : Fin r) :
    shephardCoroot r ζ j (Pi.single j 1) = 1 := by
  simp only [shephardCoroot, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

theorem cor_next {K : Type} [Field K] (r : ℕ) (ζ : K) (j : Fin r) (h : j.1 + 1 < r) :
    shephardCoroot r ζ j (Pi.single ⟨j.1 + 1, h⟩ 1) = -(1 - ζ)⁻¹ := by
  simp only [shephardCoroot, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

theorem cor_prev {K : Type} [Field K] (r : ℕ) (ζ : K) (j : Fin r) (h : j.1 + 1 < r) :
    shephardCoroot r ζ ⟨j.1 + 1, h⟩ (Pi.single j 1) = ζ * (1 - ζ)⁻¹ := by
  simp only [shephardCoroot, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

theorem cor_far {K : Type} [Field K] (r : ℕ) (ζ : K) (j k : Fin r) (h : j.1 + 2 ≤ k.1) :
    shephardCoroot r ζ j (Pi.single k 1) = 0 ∧ shephardCoroot r ζ k (Pi.single j 1) = 0 := by
  constructor
  · simp only [shephardCoroot, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | simp
  · simp only [shephardCoroot, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | simp

theorem cor0 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    shephardCoroot 2 ζ 0 v = v 0 - (1 - ζ)⁻¹ * v 1 := by
  simp [shephardCoroot]

theorem cor1 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    shephardCoroot 2 ζ 1 v = v 1 + ζ * (1 - ζ)⁻¹ * v 0 := by
  simp [shephardCoroot]

theorem s0_0 {K : Type} [Field K] (ζ : K) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (v : Fin 2 → K) :
    (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ v) 0 = ζ * v 0 + v 1 := by
  rw [refl_apply, cor0]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  linear_combination v 1 * hw

theorem s0_1 {K : Type} [Field K] (ζ : K) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (v : Fin 2 → K) :
    (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ v) 1 = v 1 := by
  have _u := hw
  rw [refl_apply]
  simp

theorem s1_0 {K : Type} [Field K] (ζ : K) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (v : Fin 2 → K) :
    (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ v) 0 = v 0 := by
  have _u := hw
  rw [refl_apply]
  simp

theorem s1_1 {K : Type} [Field K] (ζ : K) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (v : Fin 2 → K) :
    (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ v) 1 = ζ * v 1 - ζ * v 0 := by
  rw [refl_apply, cor1]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  linear_combination (-(ζ * v 0)) * hw

theorem ker_ne {K : Type} [Field K] (a b c d : K) (S T : Submodule K (Fin 2 → K))
    (hdet : a * d - b * c ≠ 0)
    (hS : ∀ v, v ∈ S ↔ a * v 0 + b * v 1 = 0) (hT : ∀ v, v ∈ T ↔ c * v 0 + d * v 1 = 0) :
    S ≠ T := by
  intro h
  have hm : (![b, -a] : Fin 2 → K) ∈ S := (hS _).2 (by simp; ring)
  rw [h] at hm
  have e := (hT _).1 hm
  simp at e
  apply hdet
  linear_combination -e

theorem comap_eq {K : Type} [Field K] (s : Module.End K (Fin 2 → K))
    (S T : Submodule K (Fin 2 → K)) (p q p' q' u : K) (hu : u ≠ 0)
    (hS : ∀ v, v ∈ S ↔ p * v 0 + q * v 1 = 0) (hT : ∀ v, v ∈ T ↔ p' * v 0 + q' * v 1 = 0)
    (hs : ∀ v, p * (s v) 0 + q * (s v) 1 = u * (p' * v 0 + q' * v 1)) :
    Submodule.comap s S = T := by
  ext v
  rw [Submodule.mem_comap, hS, hT, hs]
  simp [hu]

theorem m4_0 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g4Hyperplane ζ 0 ↔ (ζ - 1) * v 0 + (1) * v 1 = 0 := by
  have h : v ∈ g4Hyperplane ζ 0 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m4_1 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g4Hyperplane ζ 1 ↔ (-ζ) * v 0 + (ζ - 1) * v 1 = 0 := by
  have h : v ∈ g4Hyperplane ζ 1 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m4_2 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g4Hyperplane ζ 2 ↔ (1) * v 0 + (ζ) * v 1 = 0 := by
  have h : v ∈ g4Hyperplane ζ 2 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m4_3 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g4Hyperplane ζ 3 ↔ (1) * v 0 + (-ζ) * v 1 = 0 := by
  have h : v ∈ g4Hyperplane ζ 3 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem ne4_0_1 {K : Type} [Field K] (ζ : K) (h2 : (2 : K) ≠ 0) (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    g4Hyperplane ζ 0 ≠ g4Hyperplane ζ 1 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have _u3 := h2
  have d : ((ζ - 1) : K) * ((ζ - 1) : K) - ((1) : K) * ((-ζ) : K) = ((-2*ζ) : K) := by
    linear_combination ((1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply mul_ne_zero h2 hζ0; linear_combination (-1) * hU) (m4_0 ζ) (m4_1 ζ)

theorem ne4_0_2 {K : Type} [Field K] (ζ : K) (h2 : (2 : K) ≠ 0) (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    g4Hyperplane ζ 0 ≠ g4Hyperplane ζ 2 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have _u3 := h2
  have d : ((ζ - 1) : K) * ((ζ) : K) - ((1) : K) * ((1) : K) = ((-2*ζ - 2) : K) := by
    linear_combination ((1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply mul_ne_zero h2 (pow_ne_zero 2 hζ0); linear_combination hU + 2 * hζ) (m4_0 ζ) (m4_2 ζ)

theorem ne4_0_3 {K : Type} [Field K] (ζ : K) (h2 : (2 : K) ≠ 0) (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    g4Hyperplane ζ 0 ≠ g4Hyperplane ζ 3 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have _u3 := h2
  have d : ((ζ - 1) : K) * ((-ζ) : K) - ((1) : K) * ((1) : K) = ((2*ζ) : K) := by
    linear_combination ((-1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply mul_ne_zero h2 hζ0; linear_combination hU) (m4_0 ζ) (m4_3 ζ)

theorem ne4_1_2 {K : Type} [Field K] (ζ : K) (h2 : (2 : K) ≠ 0) (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    g4Hyperplane ζ 1 ≠ g4Hyperplane ζ 2 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have _u3 := h2
  have d : ((-ζ) : K) * ((ζ) : K) - ((ζ - 1) : K) * ((1) : K) = ((2) : K) := by
    linear_combination ((-1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; exact h2 hU) (m4_1 ζ) (m4_2 ζ)

theorem ne4_1_3 {K : Type} [Field K] (ζ : K) (h2 : (2 : K) ≠ 0) (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    g4Hyperplane ζ 1 ≠ g4Hyperplane ζ 3 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have _u3 := h2
  have d : ((-ζ) : K) * ((-ζ) : K) - ((ζ - 1) : K) * ((1) : K) = ((-2*ζ) : K) := by
    linear_combination ((1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply mul_ne_zero h2 hζ0; linear_combination (-1) * hU) (m4_1 ζ) (m4_3 ζ)

theorem ne4_2_3 {K : Type} [Field K] (ζ : K) (h2 : (2 : K) ≠ 0) (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    g4Hyperplane ζ 2 ≠ g4Hyperplane ζ 3 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have _u3 := h2
  have d : ((1) : K) * ((-ζ) : K) - ((ζ) : K) * ((1) : K) = ((-2*ζ) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply mul_ne_zero h2 hζ0; linear_combination (-1) * hU) (m4_2 ζ) (m4_3 ζ)

theorem c4_0_0 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g4Hyperplane ζ 0) =
      g4Hyperplane ζ 0 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (ζ - 1) (1) (ζ - 1) (1) (ζ) hζ0 (m4_0 ζ) (m4_0 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c4_0_1 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g4Hyperplane ζ 1) =
      g4Hyperplane ζ 2 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (-ζ) (ζ - 1) (1) (ζ) (-ζ^2) (neg_ne_zero.2 (pow_ne_zero 2 hζ0)) (m4_1 ζ) (m4_2 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (ζ - 1) * v 1) * hζ

theorem c4_0_2 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g4Hyperplane ζ 2) =
      g4Hyperplane ζ 3 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (ζ) (1) (-ζ) (ζ) hζ0 (m4_2 ζ) (m4_3 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (1) * v 1) * hζ

theorem c4_0_3 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g4Hyperplane ζ 3) =
      g4Hyperplane ζ 1 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (-ζ) (-ζ) (ζ - 1) (-1) (neg_ne_zero.2 one_ne_zero) (m4_3 ζ) (m4_1 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c4_1_0 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g4Hyperplane ζ 0) =
      g4Hyperplane ζ 3 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (ζ - 1) (1) (1) (-ζ) (-1) (neg_ne_zero.2 one_ne_zero) (m4_0 ζ) (m4_3 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c4_1_1 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g4Hyperplane ζ 1) =
      g4Hyperplane ζ 1 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (-ζ) (ζ - 1) (-ζ) (ζ - 1) (ζ) hζ0 (m4_1 ζ) (m4_1 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c4_1_2 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g4Hyperplane ζ 2) =
      g4Hyperplane ζ 0 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (ζ) (ζ - 1) (1) (ζ^2) (pow_ne_zero 2 hζ0) (m4_2 ζ) (m4_0 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((1 - ζ) * v 0 + (0) * v 1) * hζ

theorem c4_1_3 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g4Hyperplane ζ 3) =
      g4Hyperplane ζ 2 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (-ζ) (1) (ζ) (-ζ) (neg_ne_zero.2 hζ0) (m4_3 ζ) (m4_2 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((1) * v 0 + (0) * v 1) * hζ

theorem m8_0 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g8Hyperplane ζ 0 ↔ (ζ - 1) * v 0 + (1) * v 1 = 0 := by
  have h : v ∈ g8Hyperplane ζ 0 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m8_1 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g8Hyperplane ζ 1 ↔ (-ζ) * v 0 + (ζ - 1) * v 1 = 0 := by
  have h : v ∈ g8Hyperplane ζ 1 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m8_2 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g8Hyperplane ζ 2 ↔ (0) * v 0 + (1) * v 1 = 0 := by
  have h : v ∈ g8Hyperplane ζ 2 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m8_3 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g8Hyperplane ζ 3 ↔ (1) * v 0 + (0) * v 1 = 0 := by
  have h : v ∈ g8Hyperplane ζ 3 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m8_4 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g8Hyperplane ζ 4 ↔ (1) * v 0 + (-1) * v 1 = 0 := by
  have h : v ∈ g8Hyperplane ζ 4 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem m8_5 {K : Type} [Field K] (ζ : K) (v : Fin 2 → K) :
    v ∈ g8Hyperplane ζ 5 ↔ (1) * v 0 + (-ζ) * v 1 = 0 := by
  have h : v ∈ g8Hyperplane ζ 5 ↔ _ = (0 : K) := Iff.rfl
  exact h.trans (by
    constructor <;> intro e <;>
      (simp only [LinearMap.coe_mk, AddHom.coe_mk] at e ⊢; linear_combination e))

theorem ne8_0_1 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 0 ≠ g8Hyperplane ζ 1 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((ζ - 1) : K) * ((ζ - 1) : K) - ((1) : K) * ((-ζ) : K) = ((-ζ) : K) := by
    linear_combination ((1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply hζ0; linear_combination (-1) * hU) (m8_0 ζ) (m8_1 ζ)

theorem ne8_0_2 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 0 ≠ g8Hyperplane ζ 2 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((ζ - 1) : K) * ((1) : K) - ((1) : K) * ((0) : K) = ((ζ - 1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply sub_ne_zero.2 hζ1; linear_combination hU) (m8_0 ζ) (m8_2 ζ)

theorem ne8_0_3 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 0 ≠ g8Hyperplane ζ 3 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((ζ - 1) : K) * ((0) : K) - ((1) : K) * ((1) : K) = ((-1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply one_ne_zero (α := K); linear_combination (-1) * hU) (m8_0 ζ) (m8_3 ζ)

theorem ne8_0_4 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 0 ≠ g8Hyperplane ζ 4 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((ζ - 1) : K) * ((-1) : K) - ((1) : K) * ((1) : K) = ((-ζ) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply hζ0; linear_combination (-1) * hU) (m8_0 ζ) (m8_4 ζ)

theorem ne8_0_5 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 0 ≠ g8Hyperplane ζ 5 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((ζ - 1) : K) * ((-ζ) : K) - ((1) : K) * ((1) : K) = ((ζ) : K) := by
    linear_combination ((-1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply hζ0; linear_combination hU) (m8_0 ζ) (m8_5 ζ)

theorem ne8_1_2 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 1 ≠ g8Hyperplane ζ 2 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((-ζ) : K) * ((1) : K) - ((ζ - 1) : K) * ((0) : K) = ((-ζ) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply hζ0; linear_combination (-1) * hU) (m8_1 ζ) (m8_2 ζ)

theorem ne8_1_3 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 1 ≠ g8Hyperplane ζ 3 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((-ζ) : K) * ((0) : K) - ((ζ - 1) : K) * ((1) : K) = ((1 - ζ) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply sub_ne_zero.2 hζ1; linear_combination (-1) * hU) (m8_1 ζ) (m8_3 ζ)

theorem ne8_1_4 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 1 ≠ g8Hyperplane ζ 4 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((-ζ) : K) * ((-1) : K) - ((ζ - 1) : K) * ((1) : K) = ((1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply one_ne_zero (α := K); linear_combination hU) (m8_1 ζ) (m8_4 ζ)

theorem ne8_1_5 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 1 ≠ g8Hyperplane ζ 5 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((-ζ) : K) * ((-ζ) : K) - ((ζ - 1) : K) * ((1) : K) = ((-ζ) : K) := by
    linear_combination ((1) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply hζ0; linear_combination (-1) * hU) (m8_1 ζ) (m8_5 ζ)

theorem ne8_2_3 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 2 ≠ g8Hyperplane ζ 3 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((0) : K) * ((0) : K) - ((1) : K) * ((1) : K) = ((-1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply one_ne_zero (α := K); linear_combination (-1) * hU) (m8_2 ζ) (m8_3 ζ)

theorem ne8_2_4 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 2 ≠ g8Hyperplane ζ 4 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((0) : K) * ((-1) : K) - ((1) : K) * ((1) : K) = ((-1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply one_ne_zero (α := K); linear_combination (-1) * hU) (m8_2 ζ) (m8_4 ζ)

theorem ne8_2_5 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 2 ≠ g8Hyperplane ζ 5 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((0) : K) * ((-ζ) : K) - ((1) : K) * ((1) : K) = ((-1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply one_ne_zero (α := K); linear_combination (-1) * hU) (m8_2 ζ) (m8_5 ζ)

theorem ne8_3_4 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 3 ≠ g8Hyperplane ζ 4 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((1) : K) * ((-1) : K) - ((0) : K) * ((1) : K) = ((-1) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply one_ne_zero (α := K); linear_combination (-1) * hU) (m8_3 ζ) (m8_4 ζ)

theorem ne8_3_5 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 3 ≠ g8Hyperplane ζ 5 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((1) : K) * ((-ζ) : K) - ((0) : K) * ((1) : K) = ((-ζ) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply hζ0; linear_combination (-1) * hU) (m8_3 ζ) (m8_5 ζ)

theorem ne8_4_5 {K : Type} [Field K] (ζ : K)  (hζ1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζ : ζ ^ 2 + 1 = 0) :
    g8Hyperplane ζ 4 ≠ g8Hyperplane ζ 5 := by
  have _u1 := hζ1
  have _u2 := hζ0
  have d : ((1) : K) * ((-ζ) : K) - ((-1) : K) * ((1) : K) = ((1 - ζ) : K) := by
    linear_combination ((0) : K) * hζ
  exact ker_ne _ _ _ _ _ _ (by rw [d]; intro hU; apply sub_ne_zero.2 hζ1; linear_combination (-1) * hU) (m8_4 ζ) (m8_5 ζ)

theorem c8_0_0 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g8Hyperplane ζ 0) =
      g8Hyperplane ζ 0 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (ζ - 1) (1) (ζ - 1) (1) (ζ) hζ0 (m8_0 ζ) (m8_0 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_0_1 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g8Hyperplane ζ 1) =
      g8Hyperplane ζ 4 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (-ζ) (ζ - 1) (1) (-1) (1) one_ne_zero (m8_1 ζ) (m8_4 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((-1) * v 0 + (0) * v 1) * hζ

theorem c8_0_2 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g8Hyperplane ζ 2) =
      g8Hyperplane ζ 2 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (0) (1) (0) (1) (1) one_ne_zero (m8_2 ζ) (m8_2 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_0_3 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g8Hyperplane ζ 3) =
      g8Hyperplane ζ 5 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (0) (1) (-ζ) (ζ) hζ0 (m8_3 ζ) (m8_5 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (1) * v 1) * hζ

theorem c8_0_4 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g8Hyperplane ζ 4) =
      g8Hyperplane ζ 3 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (-1) (1) (0) (ζ) hζ0 (m8_4 ζ) (m8_3 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_0_5 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (0 : Fin 2) 1) (shephardCoroot 2 ζ 0) ζ) (g8Hyperplane ζ 5) =
      g8Hyperplane ζ 1 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (-ζ) (-ζ) (ζ - 1) (-1) (neg_ne_zero.2 one_ne_zero) (m8_5 ζ) (m8_1 ζ) ?_
  intro v
  rw [s0_0 ζ hw, s0_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_1_0 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g8Hyperplane ζ 0) =
      g8Hyperplane ζ 5 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (ζ - 1) (1) (1) (-ζ) (-1) (neg_ne_zero.2 one_ne_zero) (m8_0 ζ) (m8_5 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_1_1 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g8Hyperplane ζ 1) =
      g8Hyperplane ζ 1 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (-ζ) (ζ - 1) (-ζ) (ζ - 1) (ζ) hζ0 (m8_1 ζ) (m8_1 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_1_2 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g8Hyperplane ζ 2) =
      g8Hyperplane ζ 4 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (0) (1) (1) (-1) (-ζ) (neg_ne_zero.2 hζ0) (m8_2 ζ) (m8_4 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_1_3 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g8Hyperplane ζ 3) =
      g8Hyperplane ζ 3 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (0) (1) (0) (1) one_ne_zero (m8_3 ζ) (m8_3 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((0) * v 0 + (0) * v 1) * hζ

theorem c8_1_4 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g8Hyperplane ζ 4) =
      g8Hyperplane ζ 0 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (-1) (ζ - 1) (1) (-ζ) (neg_ne_zero.2 hζ0) (m8_4 ζ) (m8_0 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((1) * v 0 + (0) * v 1) * hζ

theorem c8_1_5 {K : Type} [Field K] (ζ : K) (hζ0 : ζ ≠ 0) (hw : (1 - ζ) * (1 - ζ)⁻¹ = 1) (hζ : ζ ^ 2 + 1 = 0) :
    Submodule.comap (pseudoRefl (Pi.single (1 : Fin 2) 1) (shephardCoroot 2 ζ 1) ζ) (g8Hyperplane ζ 5) =
      g8Hyperplane ζ 2 := by
  have _u2 := hζ0
  refine comap_eq _ _ _ (1) (-ζ) (0) (1) (1) one_ne_zero (m8_5 ζ) (m8_2 ζ) ?_
  intro v
  rw [s1_0 ζ hw, s1_1 ζ hw]
  linear_combination ((1) * v 0 + (-1) * v 1) * hζ

theorem inj_of_lt {α β : Type} [LinearOrder α] (f : α → β) (h : ∀ i j, i < j → f i ≠ f j) :
    Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (h i j hlt)
  · exact heq
  · exact absurd hij.symm (h j i hgt)

theorem part1 (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (r : V) (α : V →ₗ[K] K) (ζ : K) (m : ℕ) (hα : α r = 1) (hζ : ζ ≠ 1) (hm : ζ ^ m = 1)
    (hmin : ∀ k : ℕ, 0 < k → k < m → ζ ^ k ≠ 1) :
    pseudoRefl r α ζ r = ζ • r ∧
    LinearMap.ker (pseudoRefl r α ζ - 1) = LinearMap.ker α ∧
    pseudoRefl r α ζ ^ m = 1 ∧
    (∀ k : ℕ, 0 < k → k < m → pseudoRefl r α ζ ^ k ≠ 1) ∧
    ∀ g : V ≃ₗ[K] V,
      g.toLinearMap ∘ₗ pseudoRefl r α ζ ∘ₗ g.symm.toLinearMap =
        pseudoRefl (g r) (α ∘ₗ g.symm.toLinearMap) ζ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [refl_apply, hα]
    module
  · ext v
    have h2 : (pseudoRefl r α ζ - 1) v = -((1 - ζ) • (α v • r)) := by
      rw [LinearMap.sub_apply, refl_apply, Module.End.one_apply]
      abel
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h2]
    constructor
    · intro h1
      have h3 := congrArg α h1
      simp only [map_neg, map_smul, hα, smul_eq_mul, mul_one, map_zero, neg_eq_zero,
        mul_eq_zero] at h3
      rcases h3 with h3 | h3
      · exact absurd (sub_eq_zero.1 h3).symm hζ
      · exact h3
    · intro h
      rw [h, zero_smul, smul_zero, neg_zero]
  · refine LinearMap.ext fun v => ?_
    rw [refl_pow r α ζ hα, hm]
    simp
  · intro k hk0 hkm h
    have h1 := congrArg (fun f : Module.End K V => f r) h
    simp only [Module.End.one_apply] at h1
    rw [refl_pow r α ζ hα, hα, one_smul] at h1
    have h3 := congrArg α h1
    simp only [map_sub, map_smul, hα, smul_eq_mul, mul_one] at h3
    apply hmin k hk0 hkm
    linear_combination h3
  · intro g
    refine LinearMap.ext fun v => ?_
    simp [refl_apply]

end OMA.P_mo_247677

open OMA.S_mo_247677 OMA.P_mo_247677 in
/-- Reflection powers are computed in closed form, braid and commutation relations come from an abstract two-reflection identity with (1-ζ)^2 α(b) β(a) = -ζ, and the G4/G8 hyperplane statements reduce to 2x2 determinant units and explicit proportionality of linear forms. -/
theorem OMA.solution : type_of% @OMA.S_mo_247677.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ r α ζ m hα hζ hm hmin
    exact part1 K V r α ζ m hα hζ hm hmin
  · intro K _ r ζ hζ s
    have hc : 1 - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ)
    refine ⟨cor_self r ζ, ?_, ?_⟩
    · intro j h
      exact braid _ _ _ _ ζ _ _ (cor_self r ζ j) (cor_self r ζ _) (cor_next r ζ j h)
        (cor_prev r ζ j h) (by field_simp)
    · intro j k hjk
      exact commute _ _ _ _ ζ (cor_far r ζ j k hjk).1 (cor_far r ζ j k hjk).2
  · intro K _ ζ h2 hζ1 hζ
    have hw : (1 - ζ) * (1 - ζ)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hζ1))
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      simp at hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext v
      rw [m4_0, LinearMap.mem_ker, cor0]
      constructor
      · intro h
        linear_combination (-(1 - ζ)⁻¹) * h - v 0 * hw
      · intro h
        linear_combination (ζ - 1) * h - v 1 * hw
    · ext v
      rw [m4_1, LinearMap.mem_ker, cor1]
      constructor
      · intro h
        linear_combination (-(1 - ζ)⁻¹) * h - v 1 * hw
      · intro h
        linear_combination (ζ - 1) * h + ζ * v 0 * hw
    · apply inj_of_lt
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact ne4_0_1 ζ h2 hζ1 hζ0 hζ
      · exact ne4_0_2 ζ h2 hζ1 hζ0 hζ
      · exact ne4_0_3 ζ h2 hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ne4_1_2 ζ h2 hζ1 hζ0 hζ
      · exact ne4_1_3 ζ h2 hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ne4_2_3 ζ h2 hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · intro a i
      fin_cases a <;> fin_cases i
      · exact ⟨_, c4_0_0 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_0_1 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_0_2 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_0_3 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_1_0 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_1_1 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_1_2 ζ hζ0 hw hζ⟩
      · exact ⟨_, c4_1_3 ζ hζ0 hw hζ⟩
  · intro K _ ζ hζ1 hζ
    have hw : (1 - ζ) * (1 - ζ)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hζ1))
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      simp at hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext v
      rw [m8_0, LinearMap.mem_ker, cor0]
      constructor
      · intro h
        linear_combination (-(1 - ζ)⁻¹) * h - v 0 * hw
      · intro h
        linear_combination (ζ - 1) * h - v 1 * hw
    · ext v
      rw [m8_1, LinearMap.mem_ker, cor1]
      constructor
      · intro h
        linear_combination (-(1 - ζ)⁻¹) * h - v 1 * hw
      · intro h
        linear_combination (ζ - 1) * h + ζ * v 0 * hw
    · apply inj_of_lt
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact ne8_0_1 ζ hζ1 hζ0 hζ
      · exact ne8_0_2 ζ hζ1 hζ0 hζ
      · exact ne8_0_3 ζ hζ1 hζ0 hζ
      · exact ne8_0_4 ζ hζ1 hζ0 hζ
      · exact ne8_0_5 ζ hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ne8_1_2 ζ hζ1 hζ0 hζ
      · exact ne8_1_3 ζ hζ1 hζ0 hζ
      · exact ne8_1_4 ζ hζ1 hζ0 hζ
      · exact ne8_1_5 ζ hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ne8_2_3 ζ hζ1 hζ0 hζ
      · exact ne8_2_4 ζ hζ1 hζ0 hζ
      · exact ne8_2_5 ζ hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ne8_3_4 ζ hζ1 hζ0 hζ
      · exact ne8_3_5 ζ hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact ne8_4_5 ζ hζ1 hζ0 hζ
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · intro a i
      fin_cases a <;> fin_cases i
      · exact ⟨_, c8_0_0 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_0_1 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_0_2 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_0_3 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_0_4 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_0_5 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_1_0 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_1_1 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_1_2 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_1_3 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_1_4 ζ hζ0 hw hζ⟩
      · exact ⟨_, c8_1_5 ζ hζ0 hw hζ⟩
