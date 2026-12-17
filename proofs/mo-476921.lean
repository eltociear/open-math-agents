import OMAStatements.S_mo_476921
import Mathlib

namespace OMA.P_mo_476921

open OMA.S_mo_476921

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem om_zero (S : SurrealLikeField F) : S.omega 0 = 1 := by
  have h := S.omega_add 0 0
  rw [add_zero] at h
  have h2 : S.omega 0 * (S.omega 0 - 1) = 0 := by linear_combination (-1 : F) * h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (S.omega_pos 0).ne'
  · linear_combination h3

theorem om_neg (S : SurrealLikeField F) (x : F) : S.omega (-x) = (S.omega x)⁻¹ := by
  have h := S.omega_add x (-x)
  rw [add_neg_cancel, om_zero] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem om_mono (S : SurrealLikeField F) : StrictMono S.omega := by
  intro x y h
  have := S.omega_dom x y h 1
  simpa using this

theorem uniq (S : SurrealLikeField F) (c : F) (hc : 0 < c) (x₁ x₂ : F)
    (h1 : x₁ = S.omega (-c * x₁)) (h2 : x₂ = S.omega (-c * x₂)) : x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · exfalso
    have : -c * x₂ < -c * x₁ := by nlinarith
    have := om_mono S this
    rw [← h1, ← h2] at this
    linarith
  · exact h
  · exfalso
    have : -c * x₁ < -c * x₂ := by nlinarith
    have := om_mono S this
    rw [← h1, ← h2] at this
    linarith

theorem fix_pos (S : SurrealLikeField F) (c x : F) (h : x = S.omega (-c * x)) : 0 < x := by
  rw [h]; exact S.omega_pos _

theorem spec_sub (S : SurrealLikeField F) (q₁ q₂ : ℚ) (h1 : InFixedPointSpec S q₁)
    (h2 : InFixedPointSpec S q₂) : q₁ = q₂ := by
  obtain ⟨hq1, x₁, hx1⟩ := h1
  obtain ⟨hq2, x₂, hx2⟩ := h2
  have p1 := fix_pos S _ _ hx1
  have p2 := fix_pos S _ _ hx2
  have hq1' : (0 : F) < q₁ := by exact_mod_cast hq1
  have hq2' : (0 : F) < q₂ := by exact_mod_cast hq2
  -- show q₁ x₁ = q₂ x₂
  have key : (q₁ : F) * x₁ = q₂ * x₂ := by
    rcases lt_trichotomy (-(q₁ : F) * x₁) (-(q₂ : F) * x₂) with h | h | h
    · exfalso
      obtain ⟨n, hn⟩ := exists_nat_gt (q₁ / q₂)
      have hd := S.omega_dom _ _ h n
      rw [← hx1, ← hx2] at hd
      have hn' : (q₁ : F) < n * q₂ := by
        have : (q₁ : ℚ) < n * q₂ := by rwa [div_lt_iff₀ hq2] at hn
        exact_mod_cast this
      nlinarith
    · linarith
    · exfalso
      obtain ⟨n, hn⟩ := exists_nat_gt (q₂ / q₁)
      have hd := S.omega_dom _ _ h n
      rw [← hx1, ← hx2] at hd
      have hn' : (q₂ : F) < n * q₁ := by
        have : (q₂ : ℚ) < n * q₁ := by rwa [div_lt_iff₀ hq1] at hn
        exact_mod_cast this
      nlinarith
  have hx : x₁ = x₂ := by
    rw [hx1, hx2, neg_mul, neg_mul, key]
  rw [hx] at key
  have : ((q₁ : F) - q₂) * x₂ = 0 := by linear_combination key
  rcases mul_eq_zero.mp this with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd h p2.ne'

variable {F₁ F₂ : Type} [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
  [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]

def toRing {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂} (e : SurrealLikeIso S₁ S₂) :
    F₁ ≃+* F₂ :=
  { e.toEquiv with map_mul' := e.map_mul, map_add' := e.map_add }

theorem toRing_apply {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (x : F₁) : toRing e x = e.toEquiv x := rfl

theorem transport_fix {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (c : ℚ) (x : F₁) (hx : x = S₁.omega (-(c : F₁) * x)) :
    e.toEquiv x = S₂.omega (-(c : F₂) * e.toEquiv x) := by
  conv_lhs => rw [hx]
  rw [e.map_omega, ← toRing_apply, ← toRing_apply, map_mul, map_neg, map_ratCast]

theorem transport {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}
    (e : SurrealLikeIso S₁ S₂) (q : ℚ) (h : InFixedPointSpec S₁ q) : InFixedPointSpec S₂ q := by
  obtain ⟨hq, x, hx⟩ := h
  exact ⟨hq, e.toEquiv x, transport_fix e q x hx⟩

def isoSymm {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂} (e : SurrealLikeIso S₁ S₂) :
    SurrealLikeIso S₂ S₁ where
  toEquiv := e.toEquiv.symm
  map_add := (toRing e).symm.map_add
  map_mul := (toRing e).symm.map_mul
  map_lt := by
    intro x y hxy
    by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with h | h
    · have := e.map_lt _ _ h
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hxy (not_lt.mpr this.le)
    · have := congrArg e.toEquiv h
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hxy (by rw [this]; exact lt_irrefl _)
  map_omega := by
    intro x
    apply e.toEquiv.injective
    rw [Equiv.apply_symm_apply, e.map_omega, Equiv.apply_symm_apply]

end OMA.P_mo_476921

/-- Monomial laws from additivity/dominance; fixed points of x = ω(-q x) are unique and comparing exponents with dominance forces q₁x₁ = q₂x₂; ordered ring isomorphisms transport fixed points; rescaling multiplies q by r. -/
theorem OMA.solution : type_of% @OMA.S_mo_476921.main := by
  open OMA.S_mo_476921 OMA.P_mo_476921 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ S
    exact ⟨om_zero S, om_neg S, om_mono S, (om_mono S).injective⟩
  · intro F _ _ _ S c hc
    refine ⟨uniq S c hc, fun x hx => ⟨fix_pos S c x hx, fun n => ?_⟩⟩
    have hp := fix_pos S c x hx
    have : -c * x < 0 := by nlinarith
    have hd := S.omega_dom _ _ this n
    rw [← hx, om_zero] at hd
    exact hd
  · intro F _ _ _ S q₁ q₂ h1 h2
    exact spec_sub S q₁ q₂ h1 h2
  · intro F₁ F₂ _ _ _ _ _ _ S₁ S₂ e q
    exact ⟨transport e q, transport (isoSymm e) q⟩
  · intro F _ _ _ S e
    refine ⟨fun q x hq hx => ?_, fun n => ?_⟩
    · have hq' : (0 : F) < q := by exact_mod_cast hq
      exact uniq S q hq' _ _ (transport_fix e q x hx) hx
    · induction n with
      | zero =>
        show e.toEquiv 0 = 0
        rw [← toRing_apply, map_zero]
      | succ n ih =>
        show e.toEquiv (S.omega (iterOmega S n 0)) = S.omega (iterOmega S n 0)
        rw [e.map_omega, ih]
  · intro F _ _ _ S h1
    have resc : ∀ (r : ℚ) (hr : 0 < r) (q : ℚ),
        InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹ := by
      intro r hr q
      constructor
      · rintro ⟨hq, x, hx⟩
        have hx' : x = S.omega (-((r * q : ℚ) : F) * x) := by
          calc x = (S.rescale r hr).omega (-(q : F) * x) := hx
            _ = S.omega ((r : F) * (-(q : F) * x)) := rfl
            _ = _ := by congr 1; push_cast; ring
        have := spec_sub S (r * q) 1 ⟨mul_pos hr hq, x, hx'⟩ h1
        field_simp
        linarith
      · rintro rfl
        obtain ⟨_, x, hx⟩ := h1
        refine ⟨inv_pos.mpr hr, x, ?_⟩
        have hr' : (r : F) ≠ 0 := by exact_mod_cast hr.ne'
        calc x = S.omega (-((1 : ℚ) : F) * x) := hx
          _ = S.omega ((r : F) * (-((r⁻¹ : ℚ) : F) * x)) := by
            congr 1; push_cast; field_simp
          _ = _ := rfl
    refine ⟨resc, fun r₁ r₂ hr₁ hr₂ hne => ⟨fun e => ?_⟩⟩
    have a := (resc r₁ hr₁ r₁⁻¹).mpr rfl
    have b := (resc r₂ hr₂ r₁⁻¹).mp (transport e _ a)
    exact hne (inv_injective b)
