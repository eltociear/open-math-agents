import OMAStatements.S_mo_392364
import Mathlib

namespace OMA.P_mo_392364
open OMA.S_mo_392364

variable {ι : Type} [Fintype ι]

noncomputable def c (w : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ := (if w i = 0 then (1:ℝ) else 0) * x i

noncomputable def m (w : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, c w i x

noncomputable def Hf (w : ι → ℝ) (p : ℝ × (ι → ℝ)) : ι → ℝ :=
  fun i => (1 - p.1) * p.2 i + p.1 * (c w i p.2 / m w p.2)

omit [Fintype ι] in
theorem c_nonneg (w : ι → ℝ) (i : ι) (x : ι → ℝ) (hx : 0 ≤ x i) : 0 ≤ c w i x := by
  unfold c; split_ifs <;> simp [hx]

theorem m_pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ∀ i, 0 < w i → δ ≤ w i)
    (K : Set (Set ι)) (x : ι → ℝ) (hx : point K x) (hh : height w x < δ) : 0 < m w x := by
  obtain ⟨hx0, hx1, -⟩ := hx
  have key : ∀ i, δ * (x i - c w i x) ≤ w i * x i := by
    intro i
    unfold c
    by_cases h : w i = 0
    · simp [h]
    · have : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm h)
      simp only [h, if_false, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_right (hδ i this) (hx0 i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx1] at hs
  unfold height at hh
  unfold m
  by_contra hneg
  push Not at hneg
  nlinarith [mul_nonneg hδ0.le (neg_nonneg.mpr hneg)]

theorem height_c_zero (w : ι → ℝ) (x : ι → ℝ) (s : ℝ) :
    ∑ i, w i * (s * (c w i x / m w x)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  unfold c
  by_cases h : w i = 0 <;> simp [h]

end OMA.P_mo_392364

open OMA.S_mo_392364 OMA.P_mo_392364 in
/-- With δ below every positive vertex weight, the sublevel set has positive mass on zero-weight vertices; the straight-line homotopy to the renormalized restriction onto those vertices is the required deformation retraction. -/
theorem OMA.solution : type_of% @OMA.S_mo_392364.main := by
  intro ι _ K w hK hw
  set S : ℝ := ∑ i, if 0 < w i then (w i)⁻¹ else 0 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => ite_nonneg (inv_nonneg.mpr (hw j)) le_rfl)
  refine ⟨(1 + S)⁻¹, by positivity, ?_⟩
  have hδ : ∀ i, 0 < w i → (1 + S)⁻¹ ≤ w i := by
    intro i hi
    rw [inv_le_comm₀ (by positivity) hi]
    have : (w i)⁻¹ ≤ S := by
      have := Finset.single_le_sum (f := fun j => if 0 < w j then (w j)⁻¹ else 0)
        (fun j _ => ite_nonneg (inv_nonneg.mpr (hw j)) le_rfl) (Finset.mem_univ i)
      simpa [hi] using this
    linarith
  intro e he heδ
  have hmpos : ∀ x, low K w e x → 0 < m w x := fun x hx =>
    m_pos w hw _ (by positivity) hδ K x hx.1 (lt_of_lt_of_le hx.2 heδ)
  refine ⟨Hf w, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_pi.mpr
    intro i
    unfold Hf
    have hc : Continuous (fun p : ℝ × (ι → ℝ) => c w i p.2) := by unfold c; fun_prop
    have hm : Continuous (fun p : ℝ × (ι → ℝ) => m w p.2) := by
      unfold m c; fun_prop
    apply Continuous.continuousOn (by fun_prop) |>.add
    apply ContinuousOn.mul (by fun_prop)
    exact hc.continuousOn.div hm.continuousOn (fun p hp => ne_of_gt (hmpos p.2 hp))
  · intro x hx
    refine ⟨by funext i; simp [Hf], ?_⟩
    unfold height Hf
    simpa using height_c_zero w x 1
  · intro x hx t ht
    obtain ⟨⟨hx0, hx1, hxK⟩, hxe⟩ := hx
    have mp := hmpos x ⟨⟨hx0, hx1, hxK⟩, hxe⟩
    obtain ⟨t0, t1⟩ := ht
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      unfold Hf
      have hc := c_nonneg w i x (hx0 i)
      have h1 : 0 ≤ 1 - t := by linarith
      exact add_nonneg (mul_nonneg h1 (hx0 i)) (mul_nonneg t0 (div_nonneg hc mp.le))
    · unfold Hf
      simp only
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hx1]
      change (1 - t) * 1 + t * (m w x / m w x) = 1
      rw [div_self (ne_of_gt mp)]
      ring
    · apply hK _ hxK
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi ⊢
      by_contra hn
      have hx0' : x i = 0 := le_antisymm (not_lt.mp hn) (hx0 i)
      have : Hf w (t, x) i = 0 := by simp [Hf, c, hx0']
      linarith
    · unfold height Hf
      simp only
      have e1 : ∑ i, w i * ((1 - t) * x i + t * (c w i x / m w x)) =
          (1 - t) * ∑ i, w i * x i + ∑ i, w i * (t * (c w i x / m w x)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e1, height_c_zero, add_zero]
      have h0 : 0 ≤ ∑ i, w i * x i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx0 i))
      unfold height at hxe
      nlinarith
  · intro x hx h0 t
    obtain ⟨hx0, hx1, -⟩ := hx
    have hz : ∀ i, w i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hx0 i))).mp h0 |>
        fun h i => h i (Finset.mem_univ i)
    have hcx : ∀ i, c w i x = x i := by
      intro i
      unfold c
      by_cases h : w i = 0
      · simp [h]
      · have := hz i
        simp only [h, if_false, zero_mul]
        exact ((mul_eq_zero.mp this).resolve_left h).symm
    have hm1 : m w x = 1 := by unfold m; simp only [hcx]; exact hx1
    funext i
    simp only [Hf, hcx, hm1, div_one]
    ring
