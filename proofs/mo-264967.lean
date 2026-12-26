import OMAStatements.S_mo_264967
import Mathlib.Tactic

namespace OMA.P_mo_264967
open OMA.S_mo_264967

lemma exc_snd {V : Type} [Zero V] {m : ℕ} (i j : Fin m) :
    (exceptional V i).2 j = if j = i then 1 else 0 := rfl

lemma exc_fst {V : Type} [Zero V] {m : ℕ} (i : Fin m) :
    (exceptional V i).1 = 0 := rfl

lemma donaldson_eq {V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}
    (B : LinearMap.BilinForm ℤ V) (x y : Lattice V m) :
    donaldson B x y = B x.1 y.1 := by
  simp [donaldson, intersection]

lemma inter_exc {V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}
    (B : LinearMap.BilinForm ℤ V) (i : Fin m) (x : Lattice V m) :
    intersection B (exceptional V i) x = - x.2 i := by
  simp [intersection, exc_snd, exc_fst]

lemma canon_exc {V : Type} [Zero V] {m : ℕ} (i : Fin m) :
    canonical (exceptional V i : Lattice V m) = -1 := by
  simp [canonical, exc_snd]

lemma exc_root {V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}
    (B : LinearMap.BilinForm ℤ V) (i : Fin m) : root B (exceptional V i) := by
  refine ⟨canon_exc i, ?_, ?_⟩
  · rw [inter_exc]; simp [exc_snd]
  · intro y; rw [donaldson_eq]; simp [exc_fst]

lemma unit_vec {m : ℕ} (f : Fin m → ℤ) (h1 : ∑ i, f i = 1) (h2 : ∑ i, f i * f i = 1) :
    ∃ i, f = fun j => if j = i then 1 else 0 := by
  have hle : ∀ k, f k * f k - f k ≥ 0 := by
    intro k; nlinarith [sq_nonneg (f k), sq_nonneg (f k - 1)]
  have hsum : ∑ k, (f k * f k - f k) = 0 := by
    rw [Finset.sum_sub_distrib, h1, h2]; ring
  have hz : ∀ k, f k * f k - f k = 0 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hle k)).1 hsum k (Finset.mem_univ _)
    exact this
  have h01 : ∀ k, f k = 0 ∨ f k = 1 := by
    intro k
    have := hz k
    have : f k * (f k - 1) = 0 := by linarith [this]
    rcases mul_eq_zero.1 this with h | h
    · left; exact h
    · right; linarith
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h1
  have fi : f i = 1 := (h01 i).resolve_left hi
  refine ⟨i, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; simp [fi]
  · simp only [hji, if_false]
    rcases h01 j with h | h
    · exact h
    · exfalso
      have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k => f k * f k) (fun k _ _ => mul_self_nonneg (f k))
      rw [Finset.sum_pair (Ne.symm hji)] at this
      rw [fi, h] at this
      linarith

lemma root_exc {V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}
    (B : LinearMap.BilinForm ℤ V) (hB : ∀ v, (∀ w, B v w = 0) → v = 0)
    (x : Lattice V m) (hx : root B x) : ∃ i, x = exceptional V i := by
  obtain ⟨hc, hi, hd⟩ := hx
  have h0 : x.1 = 0 := by
    apply hB
    intro w
    have := hd (w, 0)
    rw [donaldson_eq] at this
    exact this
  have h1 : ∑ i, x.2 i = 1 := by
    simp only [canonical] at hc; linarith
  have h2 : ∑ i, x.2 i * x.2 i = 1 := by
    simp only [intersection, h0, map_zero] at hi; linarith
  obtain ⟨i, hf⟩ := unit_vec x.2 h1 h2
  exact ⟨i, Prod.ext h0 hf⟩

lemma exc_inj {V : Type} [Zero V] {m : ℕ} : Function.Injective (exceptional V : Fin m → Lattice V m) := by
  intro i j h
  have := congrArg (fun z : Lattice V m => z.2 i) h
  simp only [exc_snd] at this
  by_contra hne
  simp [hne] at this

end OMA.P_mo_264967

open Classical OMA.S_mo_264967 OMA.P_mo_264967 in
/-- Roots are exactly the exceptional classes (nondegeneracy kills the V part, then sum x_i = 1 and sum x_i^2 = 1 force a unit vector); S = image of the exceptional classes. -/
theorem OMA.solution : type_of% @OMA.S_mo_264967.main := by
  intro V _ _ B hB m
  refine ⟨?_, ?_⟩
  · intro d _ β _
    unfold localGW
    have hiff : (∃ i : Fin m, β = d • exceptional V i) ↔
        (∃ x : Lattice V m, root B x ∧ β = d • x) := by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨_, exc_root B i, hi⟩
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, rfl⟩ := root_exc B hB x hx
        exact ⟨i, hb⟩
    by_cases h : ∃ i : Fin m, β = d • exceptional V i
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  · refine ⟨Finset.univ.image (exceptional V), ?_, ?_⟩
    · intro x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, localGW]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨canon_exc i, ?_⟩
        rw [if_pos ⟨i, by simp⟩]; norm_num
      · rintro ⟨_, hne⟩
        by_cases h : ∃ i : Fin m, x = (1 : ℕ) • exceptional V i
        · obtain ⟨i, hi⟩ := h
          exact ⟨i, by simpa using hi.symm⟩
        · rw [if_neg h] at hne; exact absurd rfl hne
    · intro x y
      rw [Finset.sum_image (fun i _ j _ h => exc_inj h)]
      simp only [inter_exc, donaldson]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
