import OMAStatements.S_mo_272126
import Mathlib

namespace Pre0Mo272126

theorem rpow {E : Type*} [Ring E] [Algebra ℚ E] (r : E →ₗ[ℚ] E)
    (hm : ∀ x y, r (x * y) = r y * r x) (h1 : r 1 = 1) (x : E) (n : ℕ) :
    r (x ^ n) = r x ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ, hm, ih, pow_succ']

end Pre0Mo272126

theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  have hgen : ∀ k : Fin 4 × Fin 4, F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val
      = b k + r (b k) := by
    intro k
    rw [hb k, hm, Pre0Mo272126.rpow r hm h1, Pre0Mo272126.rpow r hm h1, hF, ha]
  apply le_antisymm
  · intro x hx
    have hx' : r x = x := by
      have := LinearMap.mem_ker.mp hx
      simpa [sub_eq_zero] using this
    obtain ⟨c, hc⟩ : ∃ c : Fin 4 × Fin 4 → ℚ, x = ∑ k, c k • b k :=
      ⟨fun k => b.repr x k, (b.sum_repr x).symm⟩
    have e2 : r x = ∑ k, c k • r (b k) := by
      have h := congrArg r hc
      rw [map_sum] at h
      simpa only [map_smul] using h
    have e3 : x = (1 / 2 : ℚ) • (x + r x) := by
      rw [hx', ← two_smul ℚ x, smul_smul]
      norm_num
    have hsum : x = ∑ k, ((1 / 2 : ℚ) * c k) • (b k + r (b k)) := by
      have e4 : x + r x = ∑ k, c k • (b k + r (b k)) := by
        simp only [smul_add, Finset.sum_add_distrib]
        rw [← hc, ← e2]
      rw [e3, e4, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨k, ?_⟩
    exact hgen k
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show (r - LinearMap.id : E →ₗ[ℚ] E) (F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val) = 0
    rw [hgen k, LinearMap.sub_apply, LinearMap.id_apply, map_add, hr (b k)]
    abel
