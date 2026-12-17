import OMAStatements.S_mo_299062
import Mathlib

namespace OMA.P_mo_299062
open OMA.S_mo_299062

theorem part1 (A : Type) [CommRing A] (pi f : A) (hpi : ∀ a : A, pi * a = 0 → a = 0)
    (hf : ∀ a : A, f * a = 0 → a = 0) : IsFlatQuot pi f ↔ IsNZDModPi pi f := by
  constructor
  · intro h g ⟨q, hq⟩
    obtain ⟨h', hh'⟩ := h q ⟨g, hq.symm⟩
    refine ⟨h', ?_⟩
    have : f * (g - pi * h') = 0 := by rw [mul_sub, hq, hh']; ring
    exact sub_eq_zero.mp (hf _ this)
  · intro h g ⟨q, hq⟩
    obtain ⟨h', hh'⟩ := h q ⟨g, hq.symm⟩
    refine ⟨h', ?_⟩
    have : pi * (g - f * h') = 0 := by rw [mul_sub, hq, hh']; ring
    exact sub_eq_zero.mp (hpi _ this)

theorem finSum_eq {R : Type*} [CommRing R] : ∀ (m : Nat) (F : Nat → R),
    finSumR m F = ∑ a ∈ Finset.range m, F a
  | 0, F => by simp [finSumR]
  | m + 1, F => by rw [finSumR, finSum_eq m F, Finset.sum_range_succ]

theorem nf_ext {k : Type*} {f g : NodeFiber k} (h1 : f.const = g.const)
    (h2 : ∀ i, f.xCoeff i = g.xCoeff i) (h3 : ∀ j, f.yCoeff j = g.yCoeff j) : f = g := by
  cases f; cases g; simp only [NodeFiber.mk.injEq]; exact ⟨h1, funext h2, funext h3⟩

theorem reflect {k : Type*} [CommRing k] (u v : Nat → k) (i : Nat) :
    ∑ a ∈ Finset.range i, u a * v (i - 1 - a) = ∑ a ∈ Finset.range i, v a * u (i - 1 - a) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [show i - 1 - (i - 1 - a) = a by omega, mul_comm]

theorem part2a (k : Type) [CommRing k] (f g h : NodeFiber k) :
       nfMul f g = nfMul g f ∧
       nfMul nfOne f = f ∧
       nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
       nfMul (nfX (k := k)) (nfY (k := k)) = nfZero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nf_ext
    · simp [nfMul, mul_comm]
    · intro i; simp only [nfMul, finSum_eq]; rw [reflect]; ring
    · intro i; simp only [nfMul, finSum_eq]; rw [reflect]; ring
  · apply nf_ext <;> simp [nfMul, nfOne, finSum_eq]
  · apply nf_ext
    · simp [nfMul, nfAdd, mul_add]
    · intro i; simp only [nfMul, nfAdd, finSum_eq, mul_add, Finset.sum_add_distrib]; ring
    · intro i; simp only [nfMul, nfAdd, finSum_eq, mul_add, Finset.sum_add_distrib]; ring
  · apply nf_ext <;> simp [nfMul, nfX, nfY, nfZero, finSum_eq]

theorem lin_x {k : Type*} [CommRing k] (a b : k) (g : NodeFiber k) (i : Nat) :
    (nfMul (linSection a b) g).xCoeff (i + 1) = a * g.xCoeff i := by
  simp only [nfMul, linSection, finSum_eq]
  rw [Finset.sum_range_succ']
  simp

theorem lin_y {k : Type*} [CommRing k] (a b : k) (g : NodeFiber k) (i : Nat) :
    (nfMul (linSection a b) g).yCoeff (i + 1) = b * g.yCoeff i := by
  simp only [nfMul, linSection, finSum_eq]
  rw [Finset.sum_range_succ']
  simp

theorem lin_x0 {k : Type*} [CommRing k] (a b : k) (g : NodeFiber k) :
    (nfMul (linSection a b) g).xCoeff 0 = a * g.const := by
  simp [nfMul, linSection, finSumR]

theorem nzd (k : Type) [Field k] (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) (g : NodeFiber k)
    (h : nfMul (linSection a b) g = nfZero) : g = nfZero := by
  have hx := congrArg NodeFiber.xCoeff h
  have hy := congrArg NodeFiber.yCoeff h
  have hc : g.const = 0 := by
    have := congrFun hx 0; rw [lin_x0] at this; simp [nfZero] at this; tauto
  apply nf_ext
  · simp [nfZero, hc]
  · intro i; have := congrFun hx (i + 1); rw [lin_x] at this; simp [nfZero] at this
    simp [nfZero]; tauto
  · intro i; have := congrFun hy (i + 1); rw [lin_y] at this; simp [nfZero] at this
    simp [nfZero]; tauto

theorem part2b (k : Type) [Field k] (a b : k) :
    (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔ (a ≠ 0 ∧ b ≠ 0) := by
  constructor
  · intro h
    constructor
    · intro ha
      have := h nfX (by apply nf_ext <;> simp [nfMul, nfX, nfZero, linSection, finSum_eq, ha])
      have := congrArg (fun g => g.xCoeff 0) this
      simp [nfX, nfZero] at this
    · intro hb
      have := h nfY (by apply nf_ext <;> simp [nfMul, nfY, nfZero, linSection, finSum_eq, hb])
      have := congrArg (fun g => g.yCoeff 0) this
      simp [nfY, nfZero] at this
  · rintro ⟨ha, hb⟩ g hg; exact nzd k a b ha hb g hg

theorem finDot_eq {k : Type*} [CommRing k] : ∀ {n : Nat} (u v : Fin n → k),
    finDot u v = ∑ i, u i * v i
  | 0, u, v => by simp [finDot]
  | n + 1, u, v => by rw [finDot, finDot_eq, Fin.sum_univ_castSucc]

theorem part3 (k : Type) [Field k] (n : Nat) (c : Fin (n + 2) → k)
    (hc : ∃ i : Fin (n + 2), c i ≠ 0) :
    ∃ x : Fin (n + 2) → k, (∃ j : Fin (n + 2), x j ≠ 0) ∧ finDot c x = 0 := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h : i = 0
    · exact ⟨1, by rw [h]; exact Fin.zero_ne_one.symm⟩
    · exact ⟨0, Ne.symm h⟩
  refine ⟨fun t => (if t = i then c j else 0) - (if t = j then c i else 0), ⟨j, ?_⟩, ?_⟩
  · simp [hj, hi]
  · rw [finDot_eq]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

noncomputable def poly {k : Type*} [Field k] {n : Nat} (l : Fin n → k) : Polynomial k :=
  ∑ i : Fin n, Polynomial.C (l i) * Polynomial.X ^ (i : ℕ)

theorem poly_eval {k : Type*} [Field k] {n : Nat} (l : Fin n → k) (t : k) :
    (poly l).eval t = finDot l (fun i => t ^ (i : ℕ)) := by
  simp [poly, finDot_eq, Polynomial.eval_finsetSum]

theorem poly_ne {k : Type*} [Field k] {n : Nat} (l : Fin n → k) (h : ∃ v, finDot l v ≠ 0) :
    poly l ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv; rw [finDot_eq]; simp [hall]
  intro h0
  have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simp at this; exact hi this
  · intro j _ hji; rw [if_neg]; intro h; exact hji (Fin.ext h.symm)
  · simp

theorem part4 (k : Type) [Field k] [DecidableEq k] (seq : Nat → k)
    (hseq : ∀ i j : Nat, seq i = seq j → i = j) (n : Nat) (ls : List (Fin n → k))
    (hls : ∀ l ∈ ls, ∃ v : Fin n → k, finDot l v ≠ 0) :
    ∃ w : Fin n → k, ∀ l ∈ ls, finDot l w ≠ 0 := by
  set Q : Polynomial k := (ls.map poly).prod with hQ
  have hQ0 : Q ≠ 0 := by
    apply List.prod_ne_zero
    intro hm
    obtain ⟨l, hl, hl0⟩ := List.mem_map.mp hm
    exact poly_ne l (hls l hl) hl0
  have hfin := Polynomial.finite_setOfPred_isRoot hQ0
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective (fun i j h => hseq i j h)
  obtain ⟨t, -, ht⟩ := hinf.exists_notMem_finite hfin
  refine ⟨fun i => t ^ (i : ℕ), fun l hl h => ht ?_⟩
  show Polynomial.IsRoot Q t
  rw [Polynomial.IsRoot, hQ, Polynomial.eval_list_prod]
  apply List.prod_eq_zero
  rw [List.map_map]
  exact List.mem_map.mpr ⟨l, hl, by simp [poly_eval, h]⟩

end OMA.P_mo_299062

open OMA.P_mo_299062 OMA.S_mo_299062 in
/-- Swap argument for regular sequences of NZDs; explicit coefficient computations in
k[x,y]/(xy); the hyperplane point c_j e_i - c_i e_j; and a moment-curve point avoiding the roots
of a nonzero product polynomial over an infinite field. -/
theorem OMA.solution : type_of% @OMA.S_mo_299062.main := by
  refine ⟨part1, ⟨part2a, part2b, fun k _ => ⟨?_, ?_⟩⟩, part3, part4⟩
  · refine ⟨nfY, fun h => ?_, ?_⟩
    · have := congrArg (fun g => g.yCoeff 0) h; simp [nfY, nfZero] at this
    · apply nf_ext <;> simp [nfMul, nfY, nfZero, linSection, finSum_eq]
  · exact fun g hg => nzd k 1 1 one_ne_zero one_ne_zero g hg
