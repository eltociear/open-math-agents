import OMAStatements.S_mse_359158
import Mathlib

namespace OMA.P_mse_359158
open OMA.S_mse_359158

theorem addSum_zero' {A : Type} [AddCommGroup A] (f : Nat → A) (hf : ∀ i, f i = 0) :
    ∀ n, addSum f n = 0
  | 0 => rfl
  | n + 1 => by simp [addSum, addSum_zero' f hf n, hf n]

theorem addSum_add' {A : Type} [AddCommGroup A] (f g : Nat → A) :
    ∀ n, addSum (fun i => f i + g i) n = addSum f n + addSum g n
  | 0 => by simp [addSum]
  | n + 1 => by simp only [addSum, addSum_add' f g n]; abel

theorem addSum_neg' {A : Type} [AddCommGroup A] (f : Nat → A) :
    ∀ n, addSum (fun i => - f i) n = - addSum f n
  | 0 => by simp [addSum]
  | n + 1 => by simp only [addSum, addSum_neg' f n]; abel

theorem addSum_single {A : Type} [AddCommGroup A] (x : A) :
    ∀ n, addSum (fun i => if i = 0 then x else 0) (n + 1) = x
  | 0 => by simp [addSum]
  | n + 1 => by
      rw [addSum, addSum_single x n]; simp

theorem orient_zero {A : Type} [AddCommGroup A] (g : Nat) (α : Nat → A) :
    orientCoboundary g α = 0 := by
  unfold orientCoboundary
  exact addSum_zero' _ (fun i => by abel) g

theorem nonOrient_eq {A : Type} [AddCommGroup A] (c : Nat) (α : Nat → A) :
    nonOrientCoboundary c α = addSum α c + addSum α c := by
  unfold nonOrientCoboundary
  exact addSum_add' α α c

theorem nonOrient_iff {A : Type} [AddCommGroup A] (c : Nat) (hc : 1 ≤ c) (c1 c2 : A) :
    NonOrientBundleEq A c c1 c2 ↔ ∃ x : A, c1 - c2 = x + x := by
  constructor
  · rintro ⟨α, h⟩
    exact ⟨addSum α c, by rw [h, nonOrient_eq]⟩
  · rintro ⟨x, h⟩
    refine ⟨fun i => if i = 0 then x else 0, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
    rw [nonOrient_eq, addSum_single, h]

theorem conj_prod {Q : Type} [Group Q] (g : Nat) (a b a' b' : Nat → Q) (q : Q)
    (h : ∀ i : Nat, i < g → a' i = q * a i * q⁻¹ ∧ b' i = q * b i * q⁻¹) :
    ∀ n, n ≤ g → surfaceCommProd a' b' n = q * surfaceCommProd a b n * q⁻¹
  | 0, _ => by simp [surfaceCommProd]
  | n + 1, hn => by
      simp only [surfaceCommProd]
      rw [conj_prod g a b a' b' q h n (by omega)]
      obtain ⟨h1, h2⟩ := h n (by omega)
      rw [h1, h2]
      group

theorem comm_prod {Q : Type} [Group Q] (hc : ∀ x y : Q, x * y = y * x) (a b : Nat → Q) :
    ∀ n, surfaceCommProd a b n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [surfaceCommProd, comm_prod hc a b n, one_mul]
      rw [hc (a n) (b n), mul_assoc, mul_assoc, mul_inv_cancel_left]
      simp

end OMA.P_mse_359158

open OMA.S_mse_359158 OMA.P_mse_359158 in
/-- Orientable coboundaries vanish, non-orientable ones are exactly doubles, punctured ones are surjective, and conjugation of surface reps is handled by an induction on commutator products. -/
theorem OMA.solution : type_of% @OMA.S_mse_359158.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ g
    refine ⟨fun c1 c2 => ?_, fun h c => ?_⟩
    · constructor
      · rintro ⟨α, hα⟩
        rw [orient_zero] at hα
        exact sub_eq_zero.mp hα
      · rintro rfl
        exact ⟨fun _ => 0, by rw [orient_zero, sub_self]⟩
    · exact ⟨fun _ => 0, by rw [orient_zero, h (c - 0)]⟩
  · intro A _ c hc
    refine ⟨nonOrient_iff c hc, ?_, ?_, ?_, ?_⟩
    · intro x
      exact (nonOrient_iff c hc x x).2 ⟨0, by simp⟩
    · intro x y h
      obtain ⟨t, ht⟩ := (nonOrient_iff c hc x y).1 h
      exact (nonOrient_iff c hc y x).2 ⟨-t, by rw [← neg_sub, ht]; abel⟩
    · intro x y z h1 h2
      obtain ⟨t, ht⟩ := (nonOrient_iff c hc x y).1 h1
      obtain ⟨s, hs⟩ := (nonOrient_iff c hc y z).1 h2
      exact (nonOrient_iff c hc x z).2 ⟨t + s, by
        rw [show x - z = (x - y) + (y - z) by abel, ht, hs]; abel⟩
    · intro h c0
      obtain ⟨x, hx⟩ := h c0
      exact (nonOrient_iff c hc c0 0).2 ⟨x, by rw [sub_zero, hx]⟩
  · intro c hc
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
      · left
        exact (nonOrient_iff c hc z 0).2 ⟨k, by omega⟩
      · right
        exact (nonOrient_iff c hc z 1).2 ⟨k, by omega⟩
    · intro h
      obtain ⟨x, hx⟩ := (nonOrient_iff c hc 0 1).1 h
      omega
  · intro A _ g k hk c1 c2
    refine ⟨fun i => if i = 2 * g then c1 - c2 else 0, ?_⟩
    unfold puncCoboundary
    rw [orient_zero, zero_add]
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    convert (addSum_single (c1 - c2) n).symm using 2
    funext j
    simp
  · intro Q _ g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      exact ⟨1, fun i _ => by simp⟩
    · rintro a b a' b' ⟨q, hq⟩
      refine ⟨q⁻¹, fun i hi => ?_⟩
      obtain ⟨h1, h2⟩ := hq i hi
      rw [h1, h2]
      constructor <;> group
    · rintro a b a' b' a'' b'' ⟨q, hq⟩ ⟨r, hr⟩
      refine ⟨r * q, fun i hi => ?_⟩
      obtain ⟨h1, h2⟩ := hq i hi
      obtain ⟨h3, h4⟩ := hr i hi
      rw [h3, h4, h1, h2]
      constructor <;> group
    · rintro a b a' b' hrep ⟨q, hq⟩
      unfold IsSurfaceRep at *
      rw [conj_prod g a b a' b' q hq g le_rfl, hrep]
      group
    · rintro rfl a b a' b'
      exact ⟨rfl, 1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · intro hc
      refine ⟨fun a b => comm_prod hc a b g, fun a b a' b' => ?_⟩
      constructor
      · rintro ⟨q, hq⟩ i hi
        obtain ⟨h1, h2⟩ := hq i hi
        rw [h1, h2, hc q (a i), hc q (b i)]
        simp
      · intro h
        exact ⟨1, fun i hi => by rw [(h i hi).1, (h i hi).2]; simp⟩
