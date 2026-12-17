import OMAStatements.S_mo_491009
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.P_mo_491009
open OMA.S_mo_491009

instance fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem form_mk (g : ℕ) (u w : evenSubmodule g) :
    weilForm g (Submodule.Quotient.mk u) (Submodule.Quotient.mk w) =
      ∑ i : Fin (2 * g + 2), u.1 i * w.1 i := rfl

theorem finrank_even (g : ℕ) : Module.finrank (ZMod 2) (evenSubmodule g) = 2 * g + 1 := by
  let φ : (Fin (2 * g + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ i, LinearMap.proj i
  have hφ : ∀ v, φ v = ∑ i, v i := by
    intro v; simp [φ, LinearMap.sum_apply]
  have hker : evenSubmodule g = LinearMap.ker φ := by
    ext v; simp only [LinearMap.mem_ker, hφ]; rfl
  have hr : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single 0 c, ?_⟩
    rw [hφ]; simp [Pi.single_apply]
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← hker] at h
  omega

theorem allOnes_ne (g : ℕ) : allOnesVec g ≠ 0 := by
  intro h
  have := congrArg (fun v : evenSubmodule g => v.1 0) h
  simp [allOnesVec] at this

theorem part1 (g : ℕ) : Module.finrank (ZMod 2) (J2 g) = 2 * g := by
  have h := Submodule.finrank_quotient_add_finrank (Submodule.span (ZMod 2) {allOnesVec g})
  rw [finrank_span_singleton (allOnes_ne g), finrank_even] at h
  change Module.finrank (ZMod 2) (↥(evenSubmodule g) ⧸ Submodule.span (ZMod 2) {allOnesVec g}) =
    2 * g
  omega

theorem zsq (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

theorem zadd (a b : ZMod 2) (h : a + b = 0) : b = a := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem alt (g : ℕ) (x : J2 g) : weilForm g x x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [form_mk]
    simp only [zsq]
    exact u.2

theorem form_ePair_mk (g : ℕ) (a b : Fin (2 * g + 2)) (u : evenSubmodule g) :
    weilForm g (ePair g a b) (Submodule.Quotient.mk u) = u.1 a + u.1 b := by
  unfold ePair
  rw [form_mk]
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem form_mk_ePair (g : ℕ) (a b : Fin (2 * g + 2)) (u : evenSubmodule g) :
    weilForm g (Submodule.Quotient.mk u) (ePair g a b) = u.1 a + u.1 b := by
  unfold ePair
  rw [form_mk]
  simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]

theorem nondeg (g : ℕ) (x : J2 g) (h : ∀ y : J2 g, weilForm g x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    have hc : ∀ a, u.1 a = u.1 0 := by
      intro a
      have := h (ePair g 0 a)
      rw [form_mk_ePair] at this
      exact zadd _ _ this
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    refine ⟨u.1 0, ?_⟩
    ext i
    simp [allOnesVec, hc i]

theorem form_ePair (g : ℕ) (i j k l : Fin (2 * g + 2)) (hij : i ≠ j) (hkl : k ≠ l) :
    weilForm g (ePair g i j) (ePair g k l) =
      ((({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card : ZMod 2) := by
  have hs : (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}) =
      Finset.univ.filter (fun m => (m = i ∨ m = j) ∧ (m = k ∨ m = l)) := by
    ext m; simp
  rw [hs, Finset.card_filter]
  push_cast
  unfold ePair
  rw [form_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases h1 : m = i <;> by_cases h2 : m = j <;> by_cases h3 : m = k <;> by_cases h4 : m = l <;>
    simp_all

theorem sign_eq (K : Type) [Field K] (n : ℕ) :
    (if (n : ZMod 2) = 0 then (1 : K) else -1) = (-1 : K) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos ((ZMod.natCast_eq_zero_iff_even).mpr h), h.neg_one_pow]
  · rw [if_neg (fun h' => (Nat.not_even_iff_odd.mpr h) ((ZMod.natCast_eq_zero_iff_even).mp h')),
      h.neg_one_pow]

theorem pair_ePair (K : Type) [Field K] (g : ℕ) (i j k l : Fin (2 * g + 2)) (hij : i ≠ j)
    (hkl : k ≠ l) : weilPairingK K g (ePair g i j) (ePair g k l) =
      (-1 : K) ^ (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card := by
  unfold weilPairingK
  rw [form_ePair g i j k l hij hkl, sign_eq]

theorem signmul (K : Type) [Field K] (a b : ZMod 2) :
    (if a + b = 0 then (1 : K) else -1) =
      (if a = 0 then (1 : K) else -1) * (if b = 0 then (1 : K) else -1) := by
  have key : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [h11]; simp

end OMA.P_mo_491009

open OMA.P_mo_491009 in
theorem OMA.solution : type_of% @OMA.S_mo_491009.main := by
  refine ⟨part1, fun g => ⟨alt g, nondeg g, form_ePair g⟩, ?_, ?_⟩
  · intro K _ h2 g
    refine ⟨?_, ?_, ?_, ?_, pair_ePair K g⟩
    · intro x y z
      unfold OMA.S_mo_491009.weilPairingK
      rw [map_add, LinearMap.add_apply, signmul]
    · intro x y z
      unfold OMA.S_mo_491009.weilPairingK
      rw [map_add, signmul]
    · intro x
      unfold OMA.S_mo_491009.weilPairingK
      rw [if_pos (alt g x)]
    · intro x hx
      apply nondeg g x
      intro y
      have := hx y
      unfold OMA.S_mo_491009.weilPairingK at this
      by_contra hne
      rw [if_neg hne] at this
      apply h2
      calc (2 : K) = 1 - (-1) := by norm_num
        _ = 0 := by rw [this]; exact sub_self 1
  · intro K _ g c hc
    have hne : ∀ a b, a ≠ b → c a - c b ≠ 0 := fun a b h => sub_ne_zero.mpr (hc.ne h)
    refine ⟨?_, ?_⟩
    · intro i j k l hij hkl hd
      rw [pair_ePair K g i j k l hij hkl, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, pow_zero]
      have hik : i ≠ k := fun h => by
        subst h; exact Finset.disjoint_left.mp hd (by simp : i ∈ ({i, j} : Finset _)) (by simp)
      have hil : i ≠ l := fun h => by
        subst h; exact Finset.disjoint_left.mp hd (by simp : i ∈ ({i, j} : Finset _)) (by simp)
      have hjk : j ≠ k := fun h => by
        subst h; exact Finset.disjoint_left.mp hd (by simp : j ∈ ({i, j} : Finset _)) (by simp)
      have hjl : j ≠ l := fun h => by
        subst h; exact Finset.disjoint_left.mp hd (by simp : j ∈ ({i, j} : Finset _)) (by simp)
      have := hne _ _ hik; have := hne _ _ hil; have := hne _ _ hjk; have := hne _ _ hjl
      have := hne _ _ hik.symm; have := hne _ _ hil.symm; have := hne _ _ hjk.symm
      have := hne _ _ hjl.symm
      unfold OMA.S_mo_491009.weierstrassRat
      field_simp
      ring
    · intro i j l hij hil hjl
      rw [pair_ePair K g i j i l hij hil]
      have hcard : (({i, j} : Finset (Fin (2 * g + 2))) ∩ {i, l}) = {i} := by
        ext m; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩ <;> first | exact h1 | exact h2 | (subst h1; exact absurd h2 hjl)
        · intro h; exact ⟨Or.inl h, Or.inl h⟩
      rw [hcard, Finset.card_singleton, pow_one]
      have := hne _ _ hij; have := hne _ _ hil; have := hne _ _ hjl
      have := hne _ _ hij.symm; have := hne _ _ hil.symm; have := hne _ _ hjl.symm
      unfold OMA.S_mo_491009.weierstrassRat
      field_simp
      ring
