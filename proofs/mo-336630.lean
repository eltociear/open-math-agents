import OMAStatements.S_mo_336630
import Mathlib

open OMA.S_mo_336630

namespace OMA.S_mo_336630.Aux

variable {k : Type} [CommRing k]

lemma lCoeff_append (f g : RawLaurent k) (m : Int) :
    lCoeff (f ++ g) m = lCoeff f m + lCoeff g m := by
  induction f with
  | nil => simp [lCoeff]
  | cons t f ih => obtain ⟨d, c⟩ := t; simp [lCoeff, ih]; ring

lemma lCoeff_neg (f : RawLaurent k) (m : Int) : lCoeff (lNeg f) m = - lCoeff f m := by
  induction f with
  | nil => simp [lNeg, lCoeff]
  | cons t f ih =>
    obtain ⟨d, c⟩ := t
    simp only [lNeg, List.map_cons, lCoeff] at ih ⊢
    rw [ih]; split_ifs <;> ring

lemma lCoeff_filter (f : RawLaurent k) (p : Int → Bool) (m : Int) :
    lCoeff (f.filter (fun t => p t.1)) m = if p m then lCoeff f m else 0 := by
  induction f with
  | nil => simp [lCoeff]
  | cons t f ih =>
    obtain ⟨d, c⟩ := t
    rw [List.filter_cons]
    by_cases hd : p d = true
    · rw [if_pos hd]; simp only [lCoeff]; rw [ih]
      by_cases hdm : d = m
      · subst hdm; simp [hd]
      · simp [hdm]
    · rw [if_neg hd]; simp only [lCoeff]; rw [ih]
      by_cases hdm : d = m
      · subst hdm; simp [hd]
      · simp [hdm]

lemma lCoeff_filter_ge (f : RawLaurent k) (a m : Int) :
    lCoeff (f.filter (fun t => decide (a ≤ t.1))) m = if a ≤ m then lCoeff f m else 0 := by
  have := lCoeff_filter f (fun d => decide (a ≤ d)) m
  simpa using this

lemma lCoeff_filter_le (f : RawLaurent k) (a m : Int) :
    lCoeff (f.filter (fun t => decide (t.1 ≤ a))) m = if m ≤ a then lCoeff f m else 0 := by
  have := lCoeff_filter f (fun d => decide (d ≤ a)) m
  simpa using this

lemma lCoeff_filter_lt (f : RawLaurent k) (a m : Int) :
    lCoeff (f.filter (fun t => decide (t.1 < a))) m = if m < a then lCoeff f m else 0 := by
  have := lCoeff_filter f (fun d => decide (d < a)) m
  simpa using this

lemma lCoeff_mono (c : k) (d m : Int) : lCoeff (lMonomial c d) m = if d = m then c else 0 := by
  simp [lMonomial, lCoeff]

lemma lCoeff_map_shift (g : RawLaurent k) (a : Int) (c : k) (m : Int) :
    lCoeff (g.map fun t₂ => (a + t₂.1, c * t₂.2)) m = c * lCoeff g (m - a) := by
  induction g with
  | nil => simp [lCoeff]
  | cons t g ih =>
    obtain ⟨d, e⟩ := t
    simp only [List.map_cons, lCoeff] at ih ⊢
    rw [ih]
    by_cases h : a + d = m
    · rw [if_pos h, if_pos (by omega)]; ring
    · rw [if_neg h, if_neg (by omega)]; ring

lemma lCoeff_mul (f g : RawLaurent k) (m : Int) :
    lCoeff (lMul f g) m = (f.map fun t => t.2 * lCoeff g (m - t.1)).sum := by
  induction f with
  | nil => simp [lMul, lCoeff]
  | cons t f ih =>
    simp only [lMul, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [lCoeff_append, lCoeff_map_shift, ih]

lemma regroup (f : RawLaurent k) (F : Int → k) (S : Finset Int) (hS : ∀ t ∈ f, t.1 ∈ S) :
    (f.map fun t => t.2 * F t.1).sum = ∑ a ∈ S, lCoeff f a * F a := by
  induction f with
  | nil => simp [lCoeff]
  | cons t f ih =>
    obtain ⟨d, c⟩ := t
    simp only [List.map_cons, List.sum_cons, lCoeff]
    rw [ih (fun t ht => hS t (List.mem_cons_of_mem _ ht))]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      hS (d, c) List.mem_cons_self, if_true]

lemma lCoeff_mul' (f g : RawLaurent k) (m : Int) :
    lCoeff (lMul f g) m = ∑ a ∈ (f.map (·.1)).toFinset, lCoeff f a * lCoeff g (m - a) := by
  rw [lCoeff_mul, regroup f (fun a => lCoeff g (m - a))]
  intro t ht
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨t, ht, rfl⟩

noncomputable def phi (f : RawLaurent k) : AddMonoidAlgebra k Int :=
  (f.map fun t => AddMonoidAlgebra.single t.1 t.2).sum

lemma phi_apply (f : RawLaurent k) (m : Int) : (phi f).coeff m = lCoeff f m := by
  induction f with
  | nil => simp [phi, lCoeff]
  | cons t f ih =>
    simp only [phi, List.map_cons, List.sum_cons] at ih ⊢
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rfl

lemma phi_map (g : RawLaurent k) (a : Int) (c : k) :
    phi (g.map fun t₂ => (a + t₂.1, c * t₂.2)) =
      AddMonoidAlgebra.single a c * phi g := by
  induction g with
  | nil => simp [phi]
  | cons t g ih =>
    simp only [phi, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add, AddMonoidAlgebra.single_mul_single]

lemma phi_mul (f g : RawLaurent k) : phi (lMul f g) = phi f * phi g := by
  induction f with
  | nil => simp [phi, lMul]
  | cons t f ih =>
    have h1 : lMul (t :: f) g = (g.map fun t₂ => (t.1 + t₂.1, t.2 * t₂.2)) ++ lMul f g := by
      simp [lMul]
    have h2 : phi (t :: f) = AddMonoidAlgebra.single t.1 t.2 + phi f := by
      simp [phi]
    have h3 : ∀ u v : RawLaurent k, phi (u ++ v) = phi u + phi v := by
      intro u v; simp [phi]
    rw [h1, h3, phi_map, ih, h2, add_mul]

lemma leq_nil_iff (f : RawLaurent k) : LEq f [] ↔ phi f = 0 := by
  constructor
  · intro h
    rw [← AddMonoidAlgebra.coeff_eq_zero]
    ext m; rw [phi_apply]; exact h m
  · intro h m; rw [← phi_apply, h]; rfl

end OMA.S_mo_336630.Aux

open OMA.S_mo_336630.Aux in
/-- Explicit inverses give the normalization bijection; Laurent coefficient bookkeeping gives the
Cech computations; integrality of k[t^2,t^3] comes from the Laurent ring `AddMonoidAlgebra k ℤ`
being a domain. -/
theorem OMA.solution : type_of% @OMA.S_mo_336630.main := by
  refine ⟨?_, ⟨ℚ, inferInstance, one_ne_zero, fun x => ?_⟩⟩
  swap
  · by_cases hx : x = 0
    · left; exact hx
    · right; exact ⟨x⁻¹, mul_inv_cancel₀ hx⟩
  intro k _ h10 hinv
  haveI : NoZeroDivisors k := ⟨fun {a b} hab => by
    rcases hinv a with ha | ⟨y, hy⟩
    · left; exact ha
    · right
      calc b = (a * y) * b := by rw [hy, one_mul]
        _ = y * (a * b) := by ring
        _ = 0 := by rw [hab, mul_zero]⟩
  -- surjectivity of the normalization
  have hsurj : ∀ p : k × k × k, OnCuspidalCubic p → ∃ q : Option k, Proj2Eq p (nuCusp q) := by
    rintro ⟨x, y, z⟩ ⟨hnz, h⟩
    simp only at h hnz
    by_cases hz : z = 0
    · subst hz
      have hx : x = 0 := by
        have : x ^ 3 = 0 := by rw [pow_three, ← mul_assoc]; rw [← h]; ring
        exact pow_eq_zero_iff (by norm_num) |>.1 this
      subst hx
      have hy : y ≠ 0 := by
        rcases hnz with h1 | h1 | h1
        · exact absurd rfl h1
        · exact h1
        · exact absurd rfl h1
      rcases hinv y with h0 | ⟨yi, hyi⟩
      · exact absurd h0 hy
      refine ⟨none, yi, y, by rw [mul_comm]; exact hyi, ?_, ?_, ?_⟩ <;> simp [nuCusp] <;>
        first | (rw [mul_comm]; exact hyi.symm) | skip
    · rcases hinv z with h0 | ⟨zi, hzi⟩
      · exact absurd h0 hz
      by_cases hx : x = 0
      · subst hx
        have hy : y = 0 := by
          have : (y * y) * z = 0 := by rw [h]; ring
          rcases mul_eq_zero.1 this with h1 | h1
          · exact mul_self_eq_zero.1 h1
          · exact absurd h1 hz
        subst hy
        refine ⟨some 0, zi, z, by rw [mul_comm]; exact hzi, ?_, ?_, ?_⟩ <;> simp [nuCusp]
        rw [mul_comm]; exact hzi.symm
      · rcases hinv x with h0 | ⟨xi, hxi⟩
        · exact absurd h0 hx
        refine ⟨some (y * xi), zi, z, by rw [mul_comm]; exact hzi, ?_, ?_, ?_⟩ <;> simp only [nuCusp]
        · linear_combination (xi ^ 2 * zi) * h - (y ^ 2 * xi ^ 2) * hzi + (x * zi * (x * xi + 1)) * hxi
        · linear_combination (-(y ^ 3 * xi ^ 3)) * hzi + (y * xi ^ 3 * zi) * h +
            (y * zi * ((x * xi) ^ 2 + x * xi + 1)) * hxi
        · linear_combination -hzi
  -- the coboundary characterization
  have hcusp_cob : ∀ h : RawLaurent k, IsCuspCoboundary h ↔ lCoeff h 1 = 0 := by
    intro h
    constructor
    · rintro ⟨f₀, f₁, ⟨_, h0⟩, h1, he⟩
      rw [he 1, lAdd, lCoeff_append, h0, h1 1 (by norm_num), add_zero]
    · intro h1
      refine ⟨h.filter (fun t => decide (2 ≤ t.1)), h.filter (fun t => decide (t.1 ≤ 1)),
        ⟨?_, ?_⟩, ?_, ?_⟩
      · intro m hm; rw [lCoeff_filter_ge, if_neg (by omega)]
      · rw [lCoeff_filter_ge, if_neg (by omega)]
      · intro m hm
        rw [lCoeff_filter_le]
        split_ifs with h'
        · have : m = 1 := by omega
          subst this; exact h1
        · rfl
      · intro m
        rw [lAdd, lCoeff_append, lCoeff_filter_ge, lCoeff_filter_le]
        by_cases hm : 2 ≤ m
        · rw [if_pos hm, if_neg (by omega), add_zero]
        · rw [if_neg hm, if_pos (by omega), zero_add]
  refine ⟨⟨?_, hsurj, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, hcusp_cob, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | t)
    · refine ⟨Or.inr (Or.inl h10), ?_⟩; simp [nuCusp]
    · refine ⟨Or.inr (Or.inr h10), ?_⟩; simp [nuCusp]; ring
  · rintro (_ | a) (_ | b) ⟨u, v, huv, h1, h2, h3⟩
    · rfl
    · simp [nuCusp] at h1 h2 h3
      exact absurd h3 h10
    · simp [nuCusp] at h1 h2 h3
      subst h3; simp at huv; exact absurd huv.symm h10
    · simp only [nuCusp] at h1 h2 h3
      have hu : u = 1 := by simpa using h3.symm
      subst hu
      simp only [one_mul] at h1 h2
      congr 1
      by_cases ha : a = 0
      · subst ha
        have : b * b = 0 := by rw [h1]; ring
        exact (mul_self_eq_zero.1 this).symm
      · have : (b - a) * (a * a) = 0 := by linear_combination (-b) * h1 + h2
        rcases mul_eq_zero.1 this with h | h
        · exact (sub_eq_zero.1 h).symm
        · exact absurd (mul_self_eq_zero.1 h) ha
  · constructor
    · intro m hm; rw [lCoeff_mono, if_neg (by omega)]
    · rw [lCoeff_mono, if_neg (by omega)]
  · intro f g ⟨hf0, hf1⟩ ⟨hg0, hg1⟩
    refine ⟨⟨fun m hm => ?_, ?_⟩, ⟨fun m hm => ?_, ?_⟩, ⟨fun m hm => ?_, ?_⟩⟩
    · rw [lAdd, lCoeff_append, hf0 m hm, hg0 m hm, add_zero]
    · rw [lAdd, lCoeff_append, hf1, hg1, add_zero]
    · rw [lCoeff_neg, hf0 m hm, neg_zero]
    · rw [lCoeff_neg, hf1, neg_zero]
    · rw [lCoeff_mul']
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a < 0
      · rw [hf0 a ha, zero_mul]
      · by_cases ha1 : a = 1
        · subst ha1; rw [hf1, zero_mul]
        · rw [hg0 (m - a) (by omega), mul_zero]
    · rw [lCoeff_mul']
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a < 0
      · rw [hf0 a ha, zero_mul]
      · by_cases ha1 : a = 1
        · subst ha1; rw [hf1, zero_mul]
        · by_cases ha0 : a = 0
          · subst ha0; rw [show (1 : Int) - 0 = 1 by norm_num, hg1, mul_zero]
          · rw [hg0 (1 - a) (by omega), mul_zero]
  · intro f g _ _ h
    rw [leq_nil_iff, leq_nil_iff]
    rw [leq_nil_iff, phi_mul] at h
    exact mul_eq_zero.1 h
  · intro f h0 h1 m
    rw [lCoeff_mono]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]
      rcases lt_or_gt_of_ne hm with h | h
      · exact h0 m h
      · exact h1 m h
  · intro h
    refine ⟨h.filter (fun t => decide (0 ≤ t.1)), h.filter (fun t => decide (t.1 < 0)),
      ?_, ?_, ?_⟩
    · intro m hm; rw [lCoeff_filter_ge, if_neg (by omega)]
    · intro m hm; rw [lCoeff_filter_lt, if_neg (by omega)]
    · intro m
      rw [lAdd, lCoeff_append, lCoeff_filter_ge, lCoeff_filter_lt]
      by_cases hm : 0 ≤ m
      · rw [if_pos hm, if_neg (by omega), add_zero]
      · rw [if_neg hm, if_pos (by omega), zero_add]
  · intro f ⟨h0, h1⟩ h2 m
    rw [lCoeff_mono]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]
      rcases lt_or_gt_of_ne hm with h | h
      · exact h0 m h
      · exact h2 m h
  · intro c; rw [lCoeff_mono, if_pos rfl]
  · rw [hcusp_cob, lCoeff_mono, if_pos rfl]; exact h10
  · intro p
    constructor
    · rintro ⟨h0, h1⟩ m
      show lCoeff p m = 0
      by_cases hm : m < 0
      · exact h0 m hm
      · have := h1 (-(m + 2)) (by omega)
        rwa [show -(-(m + 2) + 2) = m by ring] at this
    · intro h
      exact ⟨fun m _ => h m, fun m _ => h _⟩
  · intro a b
    simp [dualMul, gaEmbed]; ring
  · intro a b h
    simpa [gaEmbed] using h
  · intro A Φ hΦ hnu p q hp hq
    obtain ⟨t₁, ht₁⟩ := hsurj p hp
    obtain ⟨t₂, ht₂⟩ := hsurj q hq
    rw [hΦ _ _ ht₁, hΦ _ _ ht₂, hnu]
