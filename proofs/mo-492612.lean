import OMAStatements.S_mo_492612
import Mathlib

namespace OMA.P_mo_492612
open OMA.S_mo_492612 Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kron_mul (A C : Matrix ι ι ℤ) (B D : Matrix κ κ ℤ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem kron_one : kron (1 : Matrix ι ι ℤ) (1 : Matrix κ κ ℤ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem kron_transpose (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (kron A B).transpose = kron A.transpose B.transpose := by
  ext ⟨i, k⟩ ⟨j, l⟩; rfl

theorem kron_pow (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (l : ℕ) :
    (kron A B) ^ l = kron (A ^ l) (B ^ l) := by
  induction l with
  | zero => simp [kron_one]
  | succ l ih => rw [pow_succ, ih, kron_mul, ← pow_succ, ← pow_succ]

theorem kron_smul (a b : ℤ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    kron (a • A) (b • B) = (a * b) • kron A B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem kron_perm (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ) :
    permMatrix (Equiv.prodCongr σ₁ σ₂) = kron (permMatrix σ₁) (permMatrix σ₂) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [permMatrix, kron, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem CN (D : CartanDatum ι) : D.C * nakayama D = D.C.transpose := by
  rw [nakayama, ← Matrix.mul_assoc, D.mul_inv, Matrix.one_mul]

theorem CN_pow (D : CartanDatum ι) (l : ℕ) :
    D.C * nakayama D ^ (l + 1) = (D.C.transpose * D.Cinv) ^ l * D.C.transpose := by
  induction l with
  | zero => simp [CN]
  | succ l ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, nakayama, ← Matrix.mul_assoc
      D.C.transpose, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem tau_pow_mul (D : CartanDatum ι) (n l : ℕ) :
    tauN n D ^ l * D.C.transpose = ((-1 : ℤ) ^ (n * l)) • (D.C * nakayama D ^ (l + 1)) := by
  rw [tauN, smul_pow, CN_pow, Matrix.smul_mul, ← pow_mul]

theorem part1 (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) :
    IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ := by
  unfold IsNHomogeneous IsTwistedFracCY
  rw [tau_pow_mul]
  have hs : ((-1 : ℤ) ^ (n * l)) * ((-1 : ℤ) ^ (n * l)) = 1 := by
    rw [← mul_pow]; simp
  constructor
  · intro h
    have h2 := congrArg (fun M => ((-1 : ℤ) ^ (n * l)) • (D.Cinv * M)) h
    simp only [Matrix.mul_smul, smul_smul, hs, one_smul, ← Matrix.mul_assoc, D.inv_mul,
      Matrix.one_mul] at h2
    exact h2
  · intro h
    rw [h, Matrix.mul_smul, smul_smul, hs, one_smul]

def kronDatum (D₁ : CartanDatum ι) (D₂ : CartanDatum κ) : CartanDatum (ι × κ) :=
  ⟨kron D₁.C D₂.C, kron D₁.Cinv D₂.Cinv, by rw [kron_mul, D₁.mul_inv, D₂.mul_inv, kron_one],
    by rw [kron_mul, D₁.inv_mul, D₂.inv_mul, kron_one]⟩

theorem tau_kron (D₁ : CartanDatum ι) (D₂ : CartanDatum κ) (n₁ n₂ : ℕ) :
    tauN (n₁ + n₂) (kronDatum D₁ D₂) = kron (tauN n₁ D₁) (tauN n₂ D₂) := by
  show ((-1 : ℤ) ^ (n₁ + n₂)) • ((kron D₁.C D₂.C).transpose * kron D₁.Cinv D₂.Cinv) = _
  simp only [tauN, kron_smul, kron_transpose, kron_mul, pow_add]

theorem part2a (D₁ : CartanDatum ι) (D₂ : CartanDatum κ) :
    ∃ D : CartanDatum (ι × κ),
      D.C = kron D₁.C D₂.C ∧ D.Cinv = kron D₁.Cinv D₂.Cinv ∧
      nakayama D = kron (nakayama D₁) (nakayama D₂) ∧
      ∀ (n₁ n₂ l : ℕ) (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ),
        IsNHomogeneous D₁ n₁ l σ₁ → IsNHomogeneous D₂ n₂ l σ₂ →
        IsNHomogeneous D (n₁ + n₂) l (Equiv.prodCongr σ₁ σ₂) := by
  refine ⟨kronDatum D₁ D₂, rfl, rfl, ?_, ?_⟩
  · show kron D₁.Cinv D₂.Cinv * (kron D₁.C D₂.C).transpose = _
    simp only [nakayama, kron_transpose, kron_mul]
  · intro n₁ n₂ l σ₁ σ₂ h₁ h₂
    unfold IsNHomogeneous at *
    rw [tau_kron, kron_pow]
    show _ * (kron D₁.C D₂.C).transpose = kron D₁.C D₂.C * _
    simp only [kron_transpose, kron_mul, h₁, h₂, kron_perm]

end

theorem pow_mod_eq {k : ℕ} (T : Matrix (Fin k) (Fin k) ℤ) (h l : ℕ) (hT : T ^ h = 1) :
    T ^ l = T ^ (l % h) := by
  conv_lhs => rw [← Nat.div_add_mod l h]
  rw [pow_add, pow_mul, hT, one_pow, Matrix.one_mul]

theorem not_homog {k : ℕ} (D : CartanDatum (Fin k)) (h : ℕ) (hpos : 0 < h)
    (hT : tauN 1 D ^ h = 1)
    (hw : ∀ r < h, ∃ i j, (D.Cinv * (tauN 1 D ^ r * D.C.transpose)) i j = -1) :
    ∀ (l : ℕ) (σ : Equiv.Perm (Fin k)), ¬ IsNHomogeneous D 1 l σ := by
  intro l σ hl
  unfold IsNHomogeneous at hl
  obtain ⟨i, j, hij⟩ := hw (l % h) (Nat.mod_lt _ hpos)
  rw [← pow_mod_eq _ h l hT, hl, ← Matrix.mul_assoc, D.inv_mul, Matrix.one_mul] at hij
  simp only [permMatrix, Matrix.of_apply] at hij
  split_ifs at hij <;> omega

def dA3 : CartanDatum (Fin 3) := ⟨cartanA3Alt, !![1, 0, 0; -1, 1, -1; 0, 0, 1],
  by decide +kernel, by decide +kernel⟩
def dA5 : CartanDatum (Fin 5) := ⟨cartanA5Sym,
  !![1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, -1, 1, -1, 0; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1],
  by decide +kernel, by decide +kernel⟩
def dD4 : CartanDatum (Fin 4) := ⟨cartanD4Star,
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -1, -1, -1, 1], by decide +kernel, by decide +kernel⟩
def dC6 : CartanDatum (Fin 6) := ⟨cartanCan2222,
  !![1, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0; -1, 0, 0, 1, 0, 0; -1, 0, 0, 0, 1, 0;
    2, -1, -1, -1, -1, 1], by decide +kernel, by decide +kernel⟩
def dA2 : CartanDatum (Fin 2) := ⟨cartanA2, !![1, 0; -1, 1], by decide +kernel, by decide +kernel⟩
def dA3L : CartanDatum (Fin 3) := ⟨cartanA3Lin, !![1, 0, 0; -1, 1, 0; 0, -1, 1],
  by decide +kernel, by decide +kernel⟩
def dA4 : CartanDatum (Fin 4) := ⟨cartanA4Alt,
  !![1, 0, 0, 0; -1, 1, -1, 0; 0, 0, 1, 0; 0, 0, -1, 1], by decide +kernel, by decide +kernel⟩

theorem hA3 : IsNHomogeneous dA3 1 1 Fin.revPerm := by
  unfold IsNHomogeneous tauN permMatrix; decide +kernel
theorem hD4 : IsNHomogeneous dD4 1 2 (Equiv.refl (Fin 4)) := by
  unfold IsNHomogeneous tauN permMatrix; decide +kernel

end OMA.P_mo_492612

open OMA.S_mo_492612 OMA.P_mo_492612 in
/-- Herschend-Iyama via C N^(l+1) = (CᵀC⁻¹)^l Cᵀ; Kronecker closure from kron multiplicativity;
tensor powers by induction; explicit inverses with kernel-checked identities; non-homogeneity via
the finite order of τ and a -1 entry of C⁻¹ τ^r Cᵀ. -/
theorem OMA.solution : type_of% @OMA.S_mo_492612.main := by
  refine ⟨fun ι _ _ D n l σ => ⟨CN D, part1 D n l σ⟩, fun ι κ _ _ _ _ D₁ D₂ => part2a D₁ D₂,
    ?_, ?_, ?_⟩
  · intro n hn
    constructor
    · induction n, hn using Nat.le_induction with
      | base => exact ⟨Fin 3, inferInstance, inferInstance, dA3, Fin.revPerm, rfl, hA3⟩
      | succ n hn ih =>
        obtain ⟨ι, fι, dι, D, σ, hcard, hD⟩ := ih
        obtain ⟨D', -, -, -, hD'⟩ := part2a D dA3
        exact ⟨ι × Fin 3, inferInstance, inferInstance, D', Equiv.prodCongr σ Fin.revPerm,
          by rw [Fintype.card_prod, hcard, pow_succ]; rfl, hD' n 1 1 σ Fin.revPerm hD hA3⟩
    · induction n, hn using Nat.le_induction with
      | base => exact ⟨Fin 4, inferInstance, inferInstance, dD4, rfl, hD4⟩
      | succ n hn ih =>
        obtain ⟨ι, fι, dι, D, hcard, hD⟩ := ih
        obtain ⟨D', -, -, -, hD'⟩ := part2a D dD4
        have := hD' n 1 2 (Equiv.refl ι) (Equiv.refl (Fin 4)) hD hD4
        have e : Equiv.prodCongr (Equiv.refl ι) (Equiv.refl (Fin 4)) = Equiv.refl _ := by
          ext <;> rfl
        rw [e] at this
        exact ⟨ι × Fin 4, inferInstance, inferInstance, D',
          by rw [Fintype.card_prod, hcard, pow_succ]; rfl, this⟩
  · refine ⟨⟨dA3, Fin.revPerm, rfl, hA3, ?_⟩, ⟨dA5, Fin.revPerm, rfl, ?_, ?_⟩,
      ⟨dD4, rfl, hD4, ?_⟩, ⟨dC6, rfl, ?_, ?_⟩⟩
    · unfold IsNoProjInj; decide +kernel
    · unfold IsNHomogeneous tauN permMatrix; decide +kernel
    · unfold IsNoProjInj; decide +kernel
    · unfold IsNoProjInj; decide +kernel
    · unfold IsNHomogeneous tauN permMatrix; decide +kernel
    · unfold IsNoProjInj; decide +kernel
  · refine ⟨⟨dA2, rfl, not_homog dA2 3 (by decide) ?_ ?_⟩, ⟨dA3L, rfl, not_homog dA3L 4 (by decide) ?_ ?_⟩,
      ⟨dA4, rfl, not_homog dA4 5 (by decide) ?_ ?_⟩⟩
    all_goals first
      | (unfold tauN; decide +kernel)
