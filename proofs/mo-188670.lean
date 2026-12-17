import OMAStatements.S_mo_188670
import Mathlib

namespace OMA.P_mo_188670
open OMA.S_mo_188670

lemma eig_le {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A : V →ₗ[K] W) (B : W →ₗ[K] V) (lam : K) (hl : lam ≠ 0) :
    Module.finrank K (LinearMap.ker (B.comp A - lam • LinearMap.id)) ≤
      Module.finrank K (LinearMap.ker (A.comp B - lam • LinearMap.id)) := by
  have hmap : ∀ x ∈ LinearMap.ker (B.comp A - lam • LinearMap.id),
      A x ∈ LinearMap.ker (A.comp B - lam • LinearMap.id) := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hx ⊢
    rw [hx, map_smul]
  let f : LinearMap.ker (B.comp A - lam • LinearMap.id) →ₗ[K]
      LinearMap.ker (A.comp B - lam • LinearMap.id) :=
    (A.comp (LinearMap.ker (B.comp A - lam • LinearMap.id)).subtype).codRestrict _
      (fun x => hmap x.1 x.2)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y hxy
  have h1 : A x.1 = A y.1 := congrArg Subtype.val hxy
  have hx := x.2
  have hy := y.2
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hx hy
  apply Subtype.ext
  have : lam • x.1 = lam • y.1 := by rw [← hx, ← hy, h1]
  exact smul_right_injective V hl this

lemma intSum_eq (f : Nat → Int) : ∀ n, intSum f n = ∑ i ∈ Finset.range n, f i
  | 0 => by simp [intSum]
  | n + 1 => by rw [intSum, intSum_eq f n, Finset.sum_range_succ]

lemma intSum_succ (f : Nat → Int) (n : Nat) : intSum f (n + 1) = intSum f n + f n := rfl

lemma intSum_split (f : Nat → Int) : ∀ m, intSum f (2 * m) =
    intSum (fun t => f (2 * t)) m + intSum (fun t => f (2 * t + 1)) m
  | 0 => by simp [intSum]
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, intSum, intSum, intSum_split f m, intSum, intSum]
    ring

lemma popcount_le : ∀ n s, popcount n s ≤ n
  | 0, _ => by simp [popcount]
  | n + 1, s => by
    simp only [popcount]
    have := popcount_le n (s / 2)
    have : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

end OMA.P_mo_188670

open OMA.S_mo_188670 OMA.P_mo_188670 in
/-- Injective restriction of D₊ between nonzero eigenspaces, rank-nullity plus telescoping for Euler-Poincare, sum swap and even/odd state split for the Kauffman bracket. -/
theorem OMA.solution : type_of% @OMA.S_mo_188670.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V W _ _ _ _ _ _ Dp Dm
    refine ⟨fun lam hl => le_antisymm (eig_le Dp Dm lam hl) (eig_le Dm Dp lam hl), ?_⟩
    intro h
    have h1 := LinearMap.finrank_range_add_finrank_ker Dp
    have h2 := LinearMap.finrank_range_add_finrank_ker Dm
    omega
  · intro K _ n C _ _ _ d hd
    have key : ∀ k, intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (k + 1) =
        intSum (fun r =>
          (-1 : Int) ^ r *
            ((Module.finrank K (LinearMap.ker (d r)) : Int) -
              (if r = 0 then (0 : Int) else
                (Module.finrank K (LinearMap.range (d (r - 1))) : Int)))) (k + 1) +
          (-1 : Int) ^ k * (Module.finrank K (LinearMap.range (d k)) : Int) := by
      intro k
      induction k with
      | zero =>
        simp only [intSum, ↓reduceIte]
        have := LinearMap.finrank_range_add_finrank_ker (d 0)
        simp only [pow_zero, one_mul, zero_add, sub_zero]
        omega
      | succ k ih =>
        rw [intSum_succ, ih, intSum_succ _ (k + 1)]
        have e : (if k + 1 = 0 then (0 : Int) else
            (Module.finrank K (LinearMap.range (d (k + 1 - 1))) : Int)) =
            (Module.finrank K (LinearMap.range (d k)) : Int) := by
          rw [if_neg (by omega)]; rfl
        rw [e]
        have := LinearMap.finrank_range_add_finrank_ker (d (k + 1))
        rw [pow_succ]
        have h' : (Module.finrank K (C (k + 1)) : Int) =
            (Module.finrank K (LinearMap.range (d (k + 1))) : Int) +
              (Module.finrank K (LinearMap.ker (d (k + 1))) : Int) := by exact_mod_cast this.symm
        rw [h']
        ring
    rw [key n, hd]
    simp
  · intro n circles M q
    rw [intSum_eq]
    simp only [khovanovGradDim, intSum_eq, kauffmanBracket, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hp : popcount n s < n + 1 := Nat.lt_succ_of_le (popcount_le n s)
    rw [Finset.sum_eq_single (popcount n s)]
    · simp; ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hp) h
  · intro n circles M q
    unfold kauffmanBracket
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, intSum_split]
    simp only [popcount]
    rw [intSum_eq, intSum_eq, intSum_eq, intSum_eq, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl (fun t _ => ?_)
    · have e1 : 2 * t % 2 = 0 := by omega
      have e2 : 2 * t / 2 = t := by omega
      rw [e1, e2, zero_add]
    · have e1 : (2 * t + 1) % 2 = 1 := by omega
      have e2 : (2 * t + 1) / 2 = t := by omega
      rw [e1, e2, pow_add, pow_add, pow_add, pow_add]
      ring
