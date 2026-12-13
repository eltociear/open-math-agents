import OMAStatements.S_mo_464562
import Mathlib

namespace OMA.P_mo_464562

variable {k : Type} [Field k]

/-- The evaluation map of the statement. -/
def ev (a b : ℕ) {m : ℕ} (pts : Fin m → (k × k) × (k × k))
    (c : Fin (a + 1) × Fin (b + 1) → k) : Fin m → k :=
  fun r =>
    ∑ p : Fin (a + 1) × Fin (b + 1),
      c p * (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
        (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val

/-- The evaluation map as a linear map. -/
def L (a b : ℕ) {m : ℕ} (pts : Fin m → (k × k) × (k × k)) :
    (Fin (a + 1) × Fin (b + 1) → k) →ₗ[k] (Fin m → k) where
  toFun := ev a b pts
  map_add' := by
    intro c d
    funext r
    simp [ev, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t c
    funext r
    simp [ev, Finset.mul_sum, mul_assoc]

theorem part1 (a b : ℕ) (pts : Fin ((a + 1) * (b + 1)) → (k × k) × (k × k)) :
    Function.Surjective (ev a b pts) ↔ ∀ c, ev a b pts c = 0 → c = 0 := by
  have hfr : Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) =
      Module.finrank k (Fin ((a + 1) * (b + 1)) → k) := by
    simp
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr (f := L a b pts)
  have h' : Function.Injective (L a b pts) ↔ ∀ c, L a b pts c = 0 → c = 0 :=
    injective_iff_map_eq_zero _
  exact h.symm.trans h'

theorem part2 (a b m : ℕ) (hm : m < (a + 1) * (b + 1)) (pts : Fin m → (k × k) × (k × k)) :
    ∃ c : Fin (a + 1) × Fin (b + 1) → k, c ≠ 0 ∧ ev a b pts c = 0 := by
  have hlt : Module.finrank k (Fin m → k) < Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) := by
    simpa using hm
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L a b pts) hlt
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  exact ⟨c, hc0, LinearMap.mem_ker.mp hc⟩

theorem part3 (pts : Fin 2 → (k × k) × (k × k)) :
    (∀ c : Fin (1 + 1) × Fin (0 + 1) → k, ev 1 0 pts c = 0 → c = 0) ↔
      (pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1 ≠ 0 := by
  have hev : ∀ (c : Fin (1 + 1) × Fin (0 + 1) → k) (r : Fin 2),
      ev 1 0 pts c r = c (0, 0) * (pts r).1.1 + c (1, 0) * (pts r).1.2 := by
    intro c r
    simp [ev, Fintype.sum_prod_type, Fin.sum_univ_two]
  constructor
  · intro h hdet
    have key : ∀ u v : k, (∀ r, u * (pts r).1.1 + v * (pts r).1.2 = 0) → u = 0 ∧ v = 0 := by
      intro u v huv
      have hc := h (fun p => if p.1 = 0 then u else v) (by
        funext r
        rw [hev]
        simpa using huv r)
      exact ⟨by simpa using congrFun hc (0, 0), by simpa using congrFun hc (1, 0)⟩
    obtain ⟨hy0, hx0⟩ := key (pts 0).1.2 (-(pts 0).1.1)
      (Fin.forall_fin_two.mpr ⟨by ring, by linear_combination -hdet⟩)
    have hx0' : (pts 0).1.1 = 0 := neg_eq_zero.mp hx0
    obtain ⟨hy1, hx1⟩ := key (pts 1).1.2 (-(pts 1).1.1)
      (Fin.forall_fin_two.mpr ⟨by rw [hx0', hy0]; ring, by ring⟩)
    have hx1' : (pts 1).1.1 = 0 := neg_eq_zero.mp hx1
    have h2 := key 1 0 (Fin.forall_fin_two.mpr ⟨by rw [hx0']; ring, by rw [hx1']; ring⟩)
    exact one_ne_zero h2.1
  · intro hdet c hc
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    rw [hev] at e0 e1
    simp only [Pi.zero_apply] at e0 e1
    have c0 : c (0, 0) = 0 := by
      have h : c (0, 0) * ((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1) = 0 := by
        linear_combination (pts 1).1.2 * e0 - (pts 0).1.2 * e1
      exact (mul_eq_zero.mp h).resolve_right hdet
    have c1 : c (1, 0) = 0 := by
      have h : c (1, 0) * ((pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1) = 0 := by
        linear_combination (pts 0).1.1 * e1 - (pts 1).1.1 * e0
      exact (mul_eq_zero.mp h).resolve_right hdet
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact c0
    · exact c1

end OMA.P_mo_464562

open OMA.P_mo_464562 in
/-- Rank–nullity for the evaluation map between spaces of equal (resp. smaller) dimension, and a 2×2 determinant computation for rulings. -/
theorem OMA.solution : type_of% @OMA.S_mo_464562.main := by
  intro k _ a b evalBihom
  refine ⟨fun pts => part1 a b pts, fun m hm pts => part2 a b m hm pts, ?_⟩
  intro ha hb
  subst ha
  subst hb
  exact part3
