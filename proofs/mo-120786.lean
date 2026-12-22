import OMAStatements.S_mo_120786

namespace OMA.P_mo_120786

open OMA.S_mo_120786 HahnSeries

theorem order_mul' {x y : Series} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order :=
  order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy))

theorem order_eq_of {z : Series} {g : ℝ} (h1 : z.coeff g ≠ 0)
    (h2 : ∀ h, h < g → z.coeff h = 0) : z ≠ 0 ∧ z.order = g := by
  have hz : z ≠ 0 := ne_zero_of_coeff_ne_zero h1
  refine ⟨hz, le_antisymm (order_le_of_coeff_ne_zero h1) ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact (coeff_order_eq_zero.not.2 hz) (h2 _ hlt)

theorem arith (t p q : ℝ) (ht : 0 ≤ t)
    (A : ¬ (t < p ∧ t < q ∧ t < p + q)) (B : ¬ (p < t ∧ p < q ∧ p < p + q))
    (C : ¬ (q < t ∧ q < p ∧ q < p + q)) (D : ¬ (p + q < t ∧ p + q < p ∧ p + q < q)) :
    (p ≤ 0 ∧ q = 0) ∨ (p = 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ p ≤ t ∧ q = p) ∨ (t ≤ p ∧ q = t) ∨
      (p = t ∧ t ≤ q) := by
  rcases lt_trichotomy p 0 with h1 | h1 | h1 <;> rcases lt_trichotomy q 0 with h2 | h2 | h2 <;>
  rcases lt_trichotomy p t with h3 | h3 | h3 <;> rcases lt_trichotomy q t with h4 | h4 | h4 <;>
  rcases lt_trichotomy p q with h5 | h5 | h5 <;>
  first
  | (exfalso; linarith)
  | exact absurd ⟨by linarith, by linarith, by linarith⟩ A
  | exact absurd ⟨by linarith, by linarith, by linarith⟩ B
  | exact absurd ⟨by linarith, by linarith, by linarith⟩ C
  | exact absurd ⟨by linarith, by linarith, by linarith⟩ D
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))

theorem trop_sub (t : ℝ) (ht : 0 ≤ t) :
    tropicalization (single t (2 : ℂ)) ⊆ localSmoothing t := by
  rintro ⟨p', q'⟩ ⟨x, y, hx, hy, h, hpq'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq'
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hpq : (x * y).order = x.order + y.order := order_mul' hx hy
  have hc : ∀ m : ℝ, (single t (2 : ℂ)).coeff m + x.coeff m + y.coeff m + (x * y).coeff m = 0 := by
    intro m
    have h' := congrArg (fun z : Series => z.coeff m) h
    simpa only [coeff_add, coeff_zero] using h'
  have A : ¬ (t < x.order ∧ t < y.order ∧ t < x.order + y.order) := by
    rintro ⟨h1, h2, h3⟩
    have h' := hc t
    have e1 : x.coeff t = 0 := coeff_eq_zero_of_lt_order h1
    have e2 : y.coeff t = 0 := coeff_eq_zero_of_lt_order h2
    have e3 : (x * y).coeff t = 0 := coeff_eq_zero_of_lt_order (hpq.symm ▸ h3)
    rw [coeff_single_same, e1, e2, e3] at h'
    norm_num at h'
  have B : ¬ (x.order < t ∧ x.order < y.order ∧ x.order < x.order + y.order) := by
    rintro ⟨h1, h2, h3⟩
    have h' := hc x.order
    have e2 : y.coeff x.order = 0 := coeff_eq_zero_of_lt_order h2
    have e3 : (x * y).coeff x.order = 0 := coeff_eq_zero_of_lt_order (hpq.symm ▸ h3)
    rw [coeff_single_of_ne h1.ne, e2, e3, zero_add, add_zero, add_zero] at h'
    exact coeff_order_eq_zero.not.2 hx h'
  have C : ¬ (y.order < t ∧ y.order < x.order ∧ y.order < x.order + y.order) := by
    rintro ⟨h1, h2, h3⟩
    have h' := hc y.order
    have e2 : x.coeff y.order = 0 := coeff_eq_zero_of_lt_order h2
    have e3 : (x * y).coeff y.order = 0 := coeff_eq_zero_of_lt_order (hpq.symm ▸ h3)
    rw [coeff_single_of_ne h1.ne, e2, e3, zero_add, zero_add, add_zero] at h'
    exact coeff_order_eq_zero.not.2 hy h'
  have D : ¬ (x.order + y.order < t ∧ x.order + y.order < x.order ∧
      x.order + y.order < y.order) := by
    rintro ⟨h1, h2, h3⟩
    have h' := hc (x * y).order
    have e0 : (x * y).order ≠ t := by rw [hpq]; exact h1.ne
    have e1 : x.coeff (x * y).order = 0 := coeff_eq_zero_of_lt_order (hpq.symm ▸ h2)
    have e2 : y.coeff (x * y).order = 0 := coeff_eq_zero_of_lt_order (hpq.symm ▸ h3)
    rw [coeff_single_of_ne e0, e1, e2, zero_add, zero_add, zero_add] at h'
    exact coeff_order_eq_zero.not.2 hxy h'
  exact arith t x.order y.order ht A B C D

theorem mem_trop (c x : Series) (hx : x ≠ 0) (h1 : 1 + x ≠ 0) (hc : c + x ≠ 0) :
    (x.order, (c + x).order - (1 + x).order) ∈ tropicalization c := by
  have hy : -(c + x) * (1 + x)⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) (inv_ne_zero h1)
  have key : -(c + x) * (1 + x)⁻¹ * (1 + x) = -(c + x) := by
    rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
  refine ⟨x, -(c + x) * (1 + x)⁻¹, hx, hy, ?_, ?_⟩
  · have e : c + x + -(c + x) * (1 + x)⁻¹ + x * (-(c + x) * (1 + x)⁻¹) =
        (c + x) + -(c + x) * (1 + x)⁻¹ * (1 + x) := by ring
    rw [e, key, add_neg_cancel]
  · have h2 := order_mul' hy h1
    rw [key, order_neg] at h2
    rw [h2, add_sub_cancel_right]

theorem trop_swap (c : Series) (p q : ℝ) (h : (p, q) ∈ tropicalization c) :
    (q, p) ∈ tropicalization c := by
  obtain ⟨x, y, hx, hy, h, hpq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
  exact ⟨y, x, hy, hx, by rw [← h]; ring, rfl⟩

theorem lemA (t p : ℝ) (ht : 0 ≤ t) (hp : p ≤ 0) :
    (p, 0) ∈ tropicalization (single t (2 : ℂ)) := by
  have hx : (single p (1 : ℂ) : Series) ≠ 0 := single_ne_zero one_ne_zero
  have ox : (single p (1 : ℂ) : Series).order = p := order_single one_ne_zero
  obtain ⟨h1, o1⟩ := order_eq_of (z := 1 + single p (1 : ℂ)) (g := p)
    (by rw [coeff_add, coeff_one, coeff_single_same]; split_ifs <;> norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_one, coeff_single_of_ne hh.ne, if_neg (lt_of_lt_of_le hh hp).ne]
      norm_num)
  obtain ⟨hc, oc⟩ := order_eq_of (z := single t (2 : ℂ) + single p (1 : ℂ)) (g := p)
    (by rw [coeff_add, coeff_single, coeff_single_same]; split_ifs <;> norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_single_of_ne hh.ne,
        coeff_single_of_ne (lt_of_lt_of_le hh (hp.trans ht)).ne]
      norm_num)
  have := mem_trop _ _ hx h1 hc
  rw [ox, o1, oc, sub_self] at this
  exact this

theorem lemB (t p : ℝ) (hp : 0 < p) (hpt : p ≤ t) :
    (p, p) ∈ tropicalization (single t (2 : ℂ)) := by
  have hx : (single p (1 : ℂ) : Series) ≠ 0 := single_ne_zero one_ne_zero
  have ox : (single p (1 : ℂ) : Series).order = p := order_single one_ne_zero
  obtain ⟨h1, o1⟩ := order_eq_of (z := 1 + single p (1 : ℂ)) (g := 0)
    (by rw [coeff_add, coeff_one, coeff_single_of_ne hp.ne, if_pos rfl]; norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_one, coeff_single_of_ne (hh.trans hp).ne, if_neg hh.ne]
      norm_num)
  obtain ⟨hc, oc⟩ := order_eq_of (z := single t (2 : ℂ) + single p (1 : ℂ)) (g := p)
    (by rw [coeff_add, coeff_single, coeff_single_same]; split_ifs <;> norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_single_of_ne hh.ne,
        coeff_single_of_ne (lt_of_lt_of_le hh hpt).ne]
      norm_num)
  have := mem_trop _ _ hx h1 hc
  rw [ox, o1, oc, sub_zero] at this
  exact this

theorem lemC (t q : ℝ) (ht : 0 ≤ t) (hq : t < q) :
    (t, q) ∈ tropicalization (single t (2 : ℂ)) := by
  obtain ⟨hx, ox⟩ := order_eq_of (z := single t (-2 : ℂ) + single q (1 : ℂ)) (g := t)
    (by rw [coeff_add, coeff_single_same, coeff_single_of_ne hq.ne]; norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_single_of_ne hh.ne, coeff_single_of_ne (hh.trans hq).ne]
      norm_num)
  obtain ⟨h1, o1⟩ := order_eq_of (z := 1 + (single t (-2 : ℂ) + single q (1 : ℂ))) (g := 0)
    (by
      rw [coeff_add, coeff_add, coeff_one, coeff_single,
        coeff_single_of_ne (lt_of_le_of_lt ht hq).ne, if_pos rfl]
      split_ifs <;> norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_add, coeff_one, coeff_single_of_ne (lt_of_lt_of_le hh ht).ne,
        coeff_single_of_ne (hh.trans (lt_of_le_of_lt ht hq)).ne, if_neg hh.ne]
      norm_num)
  obtain ⟨hc, oc⟩ := order_eq_of
    (z := single t (2 : ℂ) + (single t (-2 : ℂ) + single q (1 : ℂ))) (g := q)
    (by
      rw [coeff_add, coeff_add, coeff_single_of_ne hq.ne', coeff_single_of_ne hq.ne',
        coeff_single_same]
      norm_num)
    (fun h hh => by
      rw [coeff_add, coeff_add, coeff_single, coeff_single, coeff_single_of_ne hh.ne]
      split_ifs <;> norm_num)
  have := mem_trop _ _ hx h1 hc
  rw [ox, o1, oc, sub_zero] at this
  exact this

theorem lemE (t q : ℝ) (ht : 0 ≤ t) (hq : t ≤ q) :
    (t, q) ∈ tropicalization (single t (2 : ℂ)) := by
  rcases hq.eq_or_lt with rfl | hq
  · rcases ht.eq_or_lt with rfl | ht
    · exact lemA 0 0 le_rfl le_rfl
    · exact lemB t t ht le_rfl
  · exact lemC t q ht hq

theorem trop_sup (t : ℝ) (ht : 0 ≤ t) :
    localSmoothing t ⊆ tropicalization (single t (2 : ℂ)) := by
  rintro ⟨p, q⟩ h
  have h' : (p ≤ 0 ∧ q = 0) ∨ (p = 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ p ≤ t ∧ q = p) ∨ (t ≤ p ∧ q = t) ∨
      (p = t ∧ t ≤ q) := h
  rcases h' with ⟨h1, rfl⟩ | ⟨rfl, h2⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩
  · exact lemA t p ht h1
  · exact trop_swap _ _ _ (lemA t q ht h2)
  · rcases h1.eq_or_lt with rfl | h1
    · exact lemA t 0 ht le_rfl
    · exact lemB t q h1 h2
  · exact trop_swap _ _ _ (lemE q p ht h1)
  · exact lemE p q ht h2

end OMA.P_mo_120786

open OMA.S_mo_120786 OMA.P_mo_120786 in
/-- The constant coefficient `a = 2` has the prescribed tropicalization for every `t ≥ 0`
(orders of explicit solutions and the tropical minimum-attained-twice argument), but
`HasNode c` forces `c = 1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120786.main) := by
  intro h
  have hn : HasNode (2 : ℂ) := by
    refine h (fun _ => 2) (fun _ _ => two_ne_zero) ?_ ?_
    · intro s hs
      unfold complexCoeff
      exact Continuous.continuousWithinAt (by fun_prop)
    · intro t ht
      exact Set.Subset.antisymm (trop_sub t ht) (trop_sup t ht)
  obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := hn
  have hx' : x = -1 := by linear_combination h3
  have hy' : y = -1 := by linear_combination h2
  subst hx' hy'
  norm_num at h1
