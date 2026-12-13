import OMAStatements.S_mo_393704
import Mathlib

namespace OMA.P_mo_393704

open OMA.S_mo_393704 TensorProduct

lemma repr (k : Type) [Field k] (t : PowerSeries k ⊗[k] PowerSeries k) :
    ∃ (ι : Type) (_ : Fintype ι) (f g : ι → PowerSeries k), ∀ s : Fin 2 →₀ ℕ,
      prodSeriesMap k t s =
        ∑ i, PowerSeries.coeff (s 0) (f i) * PowerSeries.coeff (s 1) (g i) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun s => by
      rw [map_zero, Finset.univ_eq_empty, Finset.sum_empty]; rfl⟩
  | tmul f g =>
    exact ⟨Unit, inferInstance, fun _ => f, fun _ => g, fun s => by
      rw [Fintype.sum_unique]; rfl⟩
  | add x y hx hy =>
    obtain ⟨ι₁, _, f₁, g₁, h₁⟩ := hx
    obtain ⟨ι₂, _, f₂, g₂, h₂⟩ := hy
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim f₁ f₂, Sum.elim g₁ g₂, fun s => ?_⟩
    rw [map_add, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← h₁, ← h₂]; rfl

end OMA.P_mo_393704

open OMA.S_mo_393704 OMA.P_mo_393704 in
/-- Every image element has a finite-rank coefficient matrix (a finite sum of rank-one terms), but the diagonal series has identity coefficient blocks of every size. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393704.main) := by
  intro h
  obtain ⟨t, ht⟩ := h ℚ (fun s => if s 0 = s 1 then 1 else 0)
  obtain ⟨ι, _, f, g, hfg⟩ := repr ℚ t
  classical
  let sp : Fin (Fintype.card ι + 1) → Fin (Fintype.card ι + 1) → (Fin 2 →₀ ℕ) :=
    fun a b => Finsupp.single 0 (a:ℕ) + Finsupp.single 1 (b:ℕ)
  let F : Matrix (Fin (Fintype.card ι + 1)) ι ℚ := fun a i => PowerSeries.coeff (a:ℕ) (f i)
  let G : Matrix ι (Fin (Fintype.card ι + 1)) ℚ := fun i b => PowerSeries.coeff (b:ℕ) (g i)
  have hFG : F * G = 1 := by
    ext a b
    have key := hfg (sp a b)
    rw [ht] at key
    have e0 : sp a b 0 = a := by simp [sp]
    have e1 : sp a b 1 = b := by simp [sp]
    beta_reduce at key
    rw [e0, e1] at key
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [F, G]
    rw [← key]
    simp [Fin.ext_iff]
  have h1 : (F * G).rank ≤ Fintype.card ι :=
    (Matrix.rank_mul_le_left F G).trans (Matrix.rank_le_card_width F)
  rw [hFG, Matrix.rank_one] at h1
  simp at h1
