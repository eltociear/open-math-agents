import OMAReductions.R_arxiv_2310_04164_R1
import Mathlib

/-!
# Split differences preclude large-prime collisions

If `f(u) - f(v)` is a product of forms `a * u + b * v + c`, a prime `p` dividing both values
divides one of the forms. A nonzero form has degree at most `n` plus the degrees of its
coefficients, so once `deg p` exceeds that bound the form vanishes and the two values agree.
-/

namespace OMA.Sol_arxiv_2310_04164_R1_H2

open Polynomial

theorem form_natDegree_le {F : Type} [Field F] (a b c u v : Polynomial F) (n : ℕ)
    (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) :
    (a * u + b * v + c).natDegree ≤ n + (a.natDegree + b.natDegree + c.natDegree) := by
  have h1 : (a * u).natDegree ≤ a.natDegree + n := natDegree_mul_le.trans (by omega)
  have h2 : (b * v).natDegree ≤ b.natDegree + n := natDegree_mul_le.trans (by omega)
  have h3 := natDegree_add_le (a * u + b * v) c
  have h4 := natDegree_add_le (a * u) (b * v)
  omega

end OMA.Sol_arxiv_2310_04164_R1_H2

open Polynomial in
theorem OMA.solution : OMA.R_arxiv_2310_04164_R1.H2 := by
  intro F _ f hs
  obtain ⟨forms, hforms⟩ := hs
  refine ⟨f.leadingCoeff.natDegree +
    (forms.map (fun a ↦ a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree)).sum,
    Nat.le_add_right _ _, ?_⟩
  intro n u v p hu hv hp hdeg hpu hpv
  have hdvd : p ∣ (forms.map (fun a ↦ a.1 * u + a.2.1 * v + a.2.2)).prod := by
    rw [← hforms u v]
    exact dvd_sub hpu hpv
  obtain ⟨L, hL, hpL⟩ := (Prime.dvd_prod_iff hp).mp hdvd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
  by_cases h0 : a.1 * u + a.2.1 * v + a.2.2 = 0
  · have : (forms.map (fun a ↦ a.1 * u + a.2.1 * v + a.2.2)).prod = 0 :=
      List.prod_eq_zero (h0 ▸ hL)
    rw [← hforms u v] at this
    exact sub_eq_zero.mp this
  · exfalso
    have h1 := natDegree_le_of_dvd hpL h0
    have h2 := OMA.Sol_arxiv_2310_04164_R1_H2.form_natDegree_le a.1 a.2.1 a.2.2 u v n hu hv
    have h3 : a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree ≤
        (forms.map (fun a ↦ a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree)).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
        (List.mem_map.mpr ⟨a, ha, rfl⟩)
    omega
