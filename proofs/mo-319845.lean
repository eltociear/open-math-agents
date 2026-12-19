import OMAStatements.S_mo_319845
import Mathlib

open MeasureTheory

namespace OMA.P_mo_319845

theorem cs {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun z => f z ^ 2) μ) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
  set m := ∫ z, f z ∂μ with hm
  have h0 : 0 ≤ ∫ z, (f z - m) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have e : (fun z => (f z - m) ^ 2) = fun z => (f z ^ 2 - (2 * m) * f z) + m ^ 2 := by
    funext z; ring
  have hsub : Integrable (fun z => f z ^ 2 - (2 * m) * f z) μ := hf2.sub (hf.const_mul (2 * m))
  rw [e, integral_add hsub (integrable_const _),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const] at h0
  simp only [probReal_univ, one_smul] at h0
  rw [← hm] at h0
  nlinarith

theorem width_anti (l B : ℝ) (hl : 0 < l) (hlB : l ≤ B) :
    OMA.S_mo_319845.width B ≤ OMA.S_mo_319845.width l := by
  unfold OMA.S_mo_319845.width
  apply Real.arsinh_le_arsinh.mpr
  have h1 : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.mpr (by linarith)
  apply one_div_le_one_div_of_le h1
  exact Real.sinh_le_sinh.mpr (by linarith)

theorem width_pos (B : ℝ) (hB : 0 < B) : 0 < OMA.S_mo_319845.width B := by
  unfold OMA.S_mo_319845.width
  apply Real.arsinh_pos_iff.mpr
  have h1 : 0 < Real.sinh (B / 2) := Real.sinh_pos_iff.mpr (by linarith)
  positivity

theorem circ_bounds (l w : ℝ) (hl : 0 < l) (hw : 0 < w) (hw1 : w ≤ 1) (t : OMA.S_mo_319845.I) :
    0 < OMA.S_mo_319845.circ l w t ∧ OMA.S_mo_319845.circ l w t ≤ l * Real.cosh 1 := by
  unfold OMA.S_mo_319845.circ
  refine ⟨mul_pos hl (Real.cosh_pos _), ?_⟩
  apply mul_le_mul_of_nonneg_left _ hl.le
  apply Real.cosh_le_cosh.mpr
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [abs_of_nonneg (mul_nonneg hw.le ht0), abs_one]
  nlinarith

end OMA.P_mo_319845

/-- Cauchy–Schwarz on each parallel loop gives len² ≤ l·cosh(w)·∫ρ²circ, and integrating over loops
with the area bound gives len²/area ≤ B·cosh 1/w for a fixed width w below width(B) ≤ width(l). -/
theorem OMA.solution : type_of% @OMA.S_mo_319845.main := by
  intro B hB
  set w := min 1 (OMA.S_mo_319845.width B / 2) with hwdef
  have hWB := OMA.P_mo_319845.width_pos B hB
  have hw : 0 < w := lt_min one_pos (by linarith)
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwW : w < OMA.S_mo_319845.width B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨B * Real.cosh 1 / w, by have := Real.cosh_pos 1; positivity, ?_⟩
  intro C P _ μ _ pants l len area hne hl harea hlen hρ
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, ?_⟩
  obtain ⟨hla, hlB⟩ := hl a ha
  have hwl : w < OMA.S_mo_319845.width (l a) :=
    lt_of_lt_of_le hwW (OMA.P_mo_319845.width_anti _ _ hla hlB)
  have hK : 0 < l a * Real.cosh 1 := mul_pos hla (Real.cosh_pos 1)
  apply Real.sSup_le _ (by have := Real.cosh_pos 1; positivity)
  rintro _ ⟨p, rfl⟩
  obtain ⟨ρ, hae, hGint, harea'⟩ := hρ a ha w hw hwl p
  set G := fun t => ∫ z, (ρ t z) ^ 2 * OMA.S_mo_319845.circ (l a) w t ∂μ with hG
  have hpt : ∀ᵐ t ∂μ, (len p a) ^ 2 ≤ (l a * Real.cosh 1) * G t := by
    filter_upwards [hae] with t ht
    obtain ⟨h1, h2, h3⟩ := ht
    obtain ⟨hc0, hcK⟩ := OMA.P_mo_319845.circ_bounds (l a) w hla hw hw1 t
    set c := OMA.S_mo_319845.circ (l a) w t
    have e2 : (fun z => (ρ t z * c) ^ 2) = fun z => (ρ t z) ^ 2 * c * c := by
      funext z; ring
    have hcs := OMA.P_mo_319845.cs μ (fun z => ρ t z * c) h1 (by rw [e2]; exact h2.mul_const c)
    have hcs' : (∫ z, ρ t z * c ∂μ) ^ 2 ≤ G t * c := calc
        (∫ z, ρ t z * c ∂μ) ^ 2 ≤ ∫ z, (ρ t z * c) ^ 2 ∂μ := hcs
        _ = ∫ z, (ρ t z) ^ 2 * c * c ∂μ := by rw [e2]
        _ = G t * c := integral_mul_const c _
    have hG0 : 0 ≤ G t := integral_nonneg (fun z => mul_nonneg (sq_nonneg _) hc0.le)
    have hl0 := hlen p a
    have hsq : (len p a) ^ 2 ≤ (∫ z, ρ t z * c ∂μ) ^ 2 := pow_le_pow_left₀ hl0 h3 2
    calc (len p a) ^ 2 ≤ G t * c := le_trans hsq hcs'
      _ ≤ G t * (l a * Real.cosh 1) := mul_le_mul_of_nonneg_left hcK hG0
      _ = (l a * Real.cosh 1) * G t := mul_comm _ _
  have hint : (len p a) ^ 2 ≤ (l a * Real.cosh 1) * ∫ t, G t ∂μ := by
    have := integral_mono_ae (integrable_const ((len p a) ^ 2)) (hGint.const_mul (l a * Real.cosh 1)) hpt
    rw [integral_const, integral_const_mul] at this
    simpa using this
  have hA := harea p
  have hlBc : l a * Real.cosh 1 ≤ B * Real.cosh 1 :=
    mul_le_mul_of_nonneg_right hlB (Real.cosh_pos 1).le
  rw [div_le_div_iff₀ hA hw]
  have hGnn : 0 ≤ ∫ t, G t ∂μ := integral_nonneg (fun t => integral_nonneg (fun z =>
    mul_nonneg (sq_nonneg _) (OMA.P_mo_319845.circ_bounds (l a) w hla hw hw1 t).1.le))
  have hc1 := Real.cosh_pos 1
  nlinarith [mul_le_mul_of_nonneg_left harea' hK.le, mul_le_mul_of_nonneg_right hlBc hGnn]
