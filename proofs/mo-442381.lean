import OMAStatements.S_mo_442381
import Mathlib

namespace OMA.P_mo_442381

def v (a : Fin 3 → ℝ) : Fin 4 → ℝ := ![a 0, a 1, a 2, 1]

lemma hv (a : Fin 3 → ℝ) : v a ≠ 0 := fun h0 => by
  have h1 := congrFun h0 3
  simp [v] at h1

def c (a : Fin 3 → ℝ) : OMA.S_mo_442381.RP3 :=
  Quotient.mk OMA.S_mo_442381.projSetoid ⟨v a, hv a⟩

lemma hc : Continuous c := by
  have h1 : Continuous (fun a : Fin 3 → ℝ => (⟨v a, hv a⟩ : {x : Fin 4 → ℝ // x ≠ 0})) := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [v] <;> fun_prop
  exact (continuous_quotient_mk' (s := OMA.S_mo_442381.projSetoid)).comp h1

end OMA.P_mo_442381

/-- Disproof: the complement of the hyperplane is the image of the affine chart (a,b,c) ↦ [a:b:c:1], a continuous image of the connected space ℝ³, hence connected. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442381.main) := by
  intro h
  apply h
  have himg : Set.range OMA.P_mo_442381.c = (OMA.S_mo_442381.RP2Sub)ᶜ := by
    ext p
    constructor
    · rintro ⟨a, rfl⟩ ⟨x, hx3, hxe⟩
      obtain ⟨t, ht, hte⟩ := Quotient.exact hxe
      have h1 := congrFun hte 3
      simp [OMA.P_mo_442381.v, hx3] at h1
    · intro hp
      induction p using Quotient.inductionOn with
      | _ x =>
        have hx3 : x.val 3 ≠ 0 := fun h0 => hp ⟨x, h0, rfl⟩
        refine ⟨![x.val 0 / x.val 3, x.val 1 / x.val 3, x.val 2 / x.val 3], ?_⟩
        apply Quotient.sound
        refine ⟨(x.val 3)⁻¹, inv_ne_zero hx3, ?_⟩
        funext i
        fin_cases i <;> simp [OMA.P_mo_442381.v, div_eq_inv_mul, hx3]
  rw [← himg]
  exact isConnected_range OMA.P_mo_442381.hc
