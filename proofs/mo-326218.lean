import OMAStatements.S_mo_326218
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_326218
open OMA.S_mo_326218

theorem part1 (u v x : Seq) : fits u v x ↔ triples u v x := by
  constructor
  · rintro ⟨a, b, h⟩ i j k; exact ⟨a, b, h i, h j, h k⟩
  · intro h
    by_cases hD : ∃ i j, u i * v j - u j * v i ≠ 0
    · obtain ⟨i, j, hij⟩ := hD
      obtain ⟨a, b, hi, hj, -⟩ := h i j i
      refine ⟨a, b, fun n => ?_⟩
      obtain ⟨a', b', hi', hj', hn⟩ := h i j n
      have ha : (a' - a) * (u i * v j - u j * v i) = 0 := by
        linear_combination v j * hi' - v j * hi - v i * hj' + v i * hj
      have hb : (b' - b) * (u i * v j - u j * v i) = 0 := by
        linear_combination u i * hj' - u i * hj - u j * hi' + u j * hi
      have ha' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hij)
      have hb' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hij)
      rw [← ha', ← hb']; exact hn
    · push Not at hD
      by_cases hz : ∃ n0, u n0 ≠ 0 ∨ v n0 ≠ 0
      · obtain ⟨n0, h0⟩ := hz
        obtain ⟨a, b, e1, -, -⟩ := h n0 n0 n0
        refine ⟨a, b, fun n => ?_⟩
        obtain ⟨a', b', e2, -, e3⟩ := h n0 n0 n
        have hm := hD n0 n
        rcases h0 with h0 | h0
        · have : u n0 * (a * u n + b * v n - x n) = 0 := by
            linear_combination (b - b') * hm + u n * e1 - u n * e2 + u n0 * e3
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)
        · have : v n0 * (a * u n + b * v n - x n) = 0 := by
            linear_combination -(a - a') * hm + v n * e1 - v n * e2 + v n0 * e3
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)
      · push Not at hz
        refine ⟨0, 0, fun n => ?_⟩
        obtain ⟨a, b, e, -, -⟩ := h n n n
        rw [(hz n).1, (hz n).2] at e
        simp only [mul_zero, zero_mul, add_zero] at e ⊢
        exact e

theorem memS (E : Submodule ℂ Seq) (p q x : E) :
    fits (p : Seq) (q : Seq) (x : Seq) ↔ x ∈ Submodule.span ℂ ({p, q} : Set E) := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, Subtype.ext (funext fun n => by simpa using h n)⟩
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, fun n => ?_⟩
    have := congrFun (congrArg Subtype.val h) n
    simpa using this

end OMA.P_mo_326218

open OMA.S_mo_326218 in
/-- Part 1: either two rows have nonzero 2×2 minor, fixing the coefficients, or all rows are parallel.
Parts 2–3: the sets fitted by a pair are closed subspaces of the finite-dimensional (hence locally
compact, Baire) space E; by Baire a countable cover forces one to be everything, and proper ones
(dimension ≤ 2 < dim E) have dense complements, whose countable intersection is dense. -/
theorem OMA.solution : type_of% @OMA.S_mo_326218.main := by
  refine ⟨OMA.P_mo_326218.part1, ?_⟩
  intro E _ P
  have : LocallyCompactSpace E := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ E
  let S : ℕ × ℕ → Submodule ℂ E := fun p => Submodule.span ℂ ({P p.1, P p.2} : Set E)
  have hS : ∀ i j (x : E), fits (P i : Seq) (P j : Seq) (x : Seq) ↔ x ∈ S (i, j) :=
    fun i j x => OMA.P_mo_326218.memS E (P i) (P j) x
  have hcl : ∀ p, IsClosed (S p : Set E) := fun p => (S p).closed_of_finiteDimensional
  refine ⟨⟨fun h => ?_, fun ⟨i, j, h⟩ x => ⟨i, j, h x⟩⟩, fun hdim => ?_⟩
  · have hU : ⋃ p, (S p : Set E) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, j, hij⟩ := h x
      exact Set.mem_iUnion.mpr ⟨(i, j), (hS i j x).mp hij⟩
    obtain ⟨p, hp⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
    have htop := Submodule.eq_top_of_nonempty_interior' (S p) hp
    exact ⟨p.1, p.2, fun x => (hS p.1 p.2 x).mpr (by rw [htop]; trivial)⟩
  · have hset : {x : E | ∀ i j, ¬ fits (P i : Seq) (P j : Seq) (x : Seq)} =
        ⋂ p : ℕ × ℕ, ((S p : Set E))ᶜ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe, Prod.forall]
      exact ⟨fun h i j hx => h i j ((hS i j x).mpr hx), fun h i j hx => h i j ((hS i j x).mp hx)⟩
    rw [hset]
    refine dense_iInter_of_isOpen (fun p => (hcl p).isOpen_compl) (fun p => ?_)
    rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    have htop := Submodule.eq_top_of_nonempty_interior' (S p) hne
    classical
    have hle : Module.finrank ℂ (S p) ≤ 2 := by
      have h1 := finrank_span_finset_le_card (R := ℂ) ({P p.1, P p.2} : Finset E)
      have h2 : ({P p.1, P p.2} : Finset E).card ≤ 2 := Finset.card_le_two
      simp only [Finset.coe_insert, Finset.coe_singleton] at h1
      exact h1.trans h2
    rw [htop, finrank_top] at hle
    omega
