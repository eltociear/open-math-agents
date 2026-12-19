import OMAStatements.S_mo_266307
import Mathlib

namespace OMA.P_mo_266307

theorem fwd {K : Type} [Field K] [CharZero K] (s t a b c : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    ((t + (s^2*(a^2-c) - b^2)/s^2/t)/2 - a)^2
      - s^2*((t - (s^2*(a^2-c) - b^2)/s^2/t)/(2*s) + b/s^2)^2
      + 2*a*((t + (s^2*(a^2-c) - b^2)/s^2/t)/2 - a)
      + 2*b*((t - (s^2*(a^2-c) - b^2)/s^2/t)/(2*s) + b/s^2) + c = 0 := by
  field_simp
  ring

theorem prod_eq {K : Type} [Field K] (s a b c x y : K) (hs : s ≠ 0)
    (h : x^2 - s^2*y^2 + 2*a*x + 2*b*y + c = 0) :
    ((x + a) + s*(y - b/s^2)) * ((x + a) - s*(y - b/s^2)) = (s^2*(a^2-c) - b^2)/s^2 := by
  field_simp
  linear_combination s^2 * h

end OMA.P_mo_266307

open OMA.S_mo_266307 OMA.P_mo_266307 in
/-- After u = s², the conic factors as (X+sY)(X−sY) = disc/s²; taking t = X+sY inverts the parametrization. -/
theorem OMA.solution : type_of% @OMA.S_mo_266307.main := by
  intro K _ _ _ D E F hex
  have himg : parametrization D E F '' source D E F = chart D E F := by
    ext ⟨u, v, x, y⟩
    constructor
    · rintro ⟨⟨s, v', t⟩, ⟨hs, hd, ht⟩, he⟩
      simp only [parametrization, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      refine ⟨pow_ne_zero 2 hs, hd, ?_⟩
      have := fwd s t (valAt D (s^2) v') (valAt E (s^2) v') (valAt F (s^2) v') hs ht
      simp only [disc]
      convert this using 2
    · rintro ⟨hu, hd, he⟩
      obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
      subst hs2
      have hs : s ≠ 0 := by rintro rfl; exact hu (by ring)
      set a := valAt D (s^2) v
      set b := valAt E (s^2) v
      set c := valAt F (s^2) v
      have hp := prod_eq s a b c x y hs he
      have hd' : s^2*(a^2-c) - b^2 ≠ 0 := hd
      set t := (x + a) + s*(y - b/s^2) with ht_def
      have ht : t ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp
        exact hd' ((div_eq_zero_iff.mp hp.symm).resolve_right (pow_ne_zero 2 hs))
      have hw : (s^2*(a^2-c) - b^2)/s^2/t = (x + a) - s*(y - b/s^2) := by
        rw [← hp]; field_simp
      refine ⟨(s, v, t), ⟨hs, hd, ht⟩, ?_⟩
      simp only [parametrization, disc]
      show (s^2, v, (t + (s^2*(a^2-c) - b^2)/s^2/t)/2 - a,
        (t - (s^2*(a^2-c) - b^2)/s^2/t)/(2*s) + b/s^2) = (s^2, v, x, y)
      rw [hw, ht_def]
      simp only [Prod.mk.injEq, true_and]
      constructor
      · field_simp; ring
      · field_simp; ring
  refine ⟨himg, ?_⟩
  obtain ⟨u, v, hu, hd⟩ := hex
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
  have hs : s ≠ 0 := by rintro rfl; exact hu (by rw [← hs2]; ring)
  rw [← himg]
  exact ⟨_, ⟨(s, v, 1), ⟨hs, by rw [hs2]; exact hd, one_ne_zero⟩, rfl⟩⟩
