import OMAStatements.S_mo_136724
import Mathlib

-- Credit: @pankajarm

namespace OMA.P_mo_136724
open OMA.S_mo_136724 Real

lemma A_le {x a s : ℝ} (hx : 0 < x) (hxa : x ≤ a) (hs0 : 0 ≤ s) (hs : a ^ 2 - 1 ≤ s ^ 2) :
    arcosh x ≤ log (a + s) := by
  unfold arcosh
  apply Real.log_le_log (add_pos_of_pos_of_nonneg hx (Real.sqrt_nonneg _))
  apply add_le_add hxa
  rw [Real.sqrt_le_left hs0]
  nlinarith

lemma A_ge {x a s : ℝ} (ha : 0 < a) (hax : a ≤ x) (hs0 : 0 ≤ s) (hs : s ^ 2 ≤ a ^ 2 - 1) :
    log (a + s) ≤ arcosh x := by
  unfold arcosh
  apply Real.log_le_log (add_pos_of_pos_of_nonneg ha hs0)
  apply add_le_add hax
  have h1 : s = √(s ^ 2) := (Real.sqrt_sq hs0).symm
  rw [h1]
  apply Real.sqrt_le_sqrt
  nlinarith

lemma sqrt3_bounds : (1.732 : ℝ) ≤ √3 ∧ √3 ≤ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

lemma lemT : regularHyperbolicPolygonPerimeter 3 (6 / 10 ^ 6) ≤ 6 * 0.0031 := by
  have e : π / ((3 : ℕ) : ℝ) + (6 / 10 ^ 6) / (2 * ((3 : ℕ) : ℝ)) = π / 3 + 1 / 10 ^ 6 := by
    push_cast; ring
  have e0 : π / ((3 : ℕ) : ℝ) = π / 3 := by push_cast; ring
  unfold regularHyperbolicPolygonPerimeter
  rw [e, e0]
  have hc : (1 / 2 : ℝ) * (1 - 3 / 10 ^ 6) ≤ cos (π / 3 + 1 / 10 ^ 6) := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 10 ^ 6 : ℝ))
    have h2 := Real.sin_le (x := (1 / 10 ^ 6 : ℝ)) (by norm_num)
    have h3 : 0 ≤ sin (1 / 10 ^ 6 : ℝ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have h4 : √3 / 2 * sin (1 / 10 ^ 6 : ℝ) ≤ 1 * (1 / 10 ^ 6) :=
      mul_le_mul (by linarith [sqrt3_bounds.2]) h2 h3 (by norm_num)
    nlinarith
  have hpos : 0 < cos (π / 3 + 1 / 10 ^ 6) := lt_of_lt_of_le (by norm_num) hc
  have hρ : cos (π / 3) / cos (π / 3 + 1 / 10 ^ 6) ≤ 1 + 4 / 10 ^ 6 := by
    rw [div_le_iff₀ hpos, Real.cos_pi_div_three]
    nlinarith
  have hρ0 : 0 < cos (π / 3) / cos (π / 3 + 1 / 10 ^ 6) := by
    apply div_pos _ hpos
    rw [Real.cos_pi_div_three]; norm_num
  have h5 := A_le hρ0 hρ (s := 0.003) (by norm_num) (by norm_num)
  have h6 := Real.log_le_sub_one_of_pos (x := (1 + 4 / 10 ^ 6 + 0.003 : ℝ)) (by norm_num)
  have h7 : (1 + 4 / 10 ^ 6 + 0.003 : ℝ) - 1 ≤ 0.0031 := by norm_num
  push_cast
  linarith

lemma lemB : regularHyperbolicPolygonPerimeter 18 (4 * π - 36 / 10 ^ 6) ≤
    36 * log 1.7324 := by
  have e : π / ((18 : ℕ) : ℝ) + (4 * π - 36 / 10 ^ 6) / (2 * ((18 : ℕ) : ℝ))
      = π / 6 - 1 / 10 ^ 6 := by
    push_cast; ring
  unfold regularHyperbolicPolygonPerimeter
  rw [e]
  have hπ := Real.pi_gt_three
  have hc : √3 / 2 ≤ cos (π / 6 - 1 / 10 ^ 6) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by norm_num)
  have hpos : 0 < cos (π / 6 - 1 / 10 ^ 6) := lt_of_lt_of_le (by linarith [sqrt3_bounds.1]) hc
  have hn1 : cos (π / ((18 : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
  have hn0 : 0 < cos (π / ((18 : ℕ) : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < π / ((18 : ℕ) : ℝ) := by positivity
      linarith
    · push_cast; linarith
  have hρ : cos (π / ((18 : ℕ) : ℝ)) / cos (π / 6 - 1 / 10 ^ 6) ≤ 1.1548 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sqrt3_bounds.1]
  have h5 := A_le (div_pos hn0 hpos) hρ (s := 0.5776) (by norm_num) (by norm_num)
  have h6 : (1.1548 + 0.5776 : ℝ) = 1.7324 := by norm_num
  rw [h6] at h5
  push_cast
  linarith

lemma lemR : 24 * log 2.296 ≤ rightAngledRegularHyperbolicPolygonPerimeter (8 * 2 - 4) 2 := by
  have e : π / ((12 : ℕ) : ℝ) + (2 * π * (2 * ((2 : ℕ) : ℝ) - 2)) / (2 * ((12 : ℕ) : ℝ))
      = π / 4 := by
    push_cast; ring
  have e0 : π / ((12 : ℕ) : ℝ) = π / 3 - π / 4 := by push_cast; ring
  have e1 : (8 * 2 - 4 : ℕ) = 12 := by norm_num
  unfold rightAngledRegularHyperbolicPolygonPerimeter regularHyperbolicPolygonPerimeter
    hyperbolicClosedSurfaceArea
  rw [e1, e, e0, Real.cos_sub, Real.cos_pi_div_three, Real.cos_pi_div_four,
    Real.sin_pi_div_three, Real.sin_pi_div_four]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have er : (1 / 2 * (√2 / 2) + √3 / 2 * (√2 / 2)) / (√2 / 2) = (1 + √3) / 2 := by
    field_simp
  rw [er]
  have h5 := A_ge (x := (1 + √3) / 2) (a := 1.366) (s := 0.93) (by norm_num)
    (by linarith [sqrt3_bounds.1]) (by norm_num) (by norm_num)
  have h6 : (1.366 + 0.93 : ℝ) = 2.296 := by norm_num
  rw [h6] at h5
  push_cast
  linarith

lemma num : 36 * log 1.7324 + 36 * (0.0031 : ℝ) < 24 * log 2.296 := by
  have h := Real.log_le_sub_one_of_pos (x := (1.7324 ^ 3 / 2.296 ^ 2 : ℝ)) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  have h2 : (1.7324 ^ 3 / 2.296 ^ 2 : ℝ) - 1 ≤ -0.0137 := by norm_num
  push_cast at h
  linarith

def μ0 : Fin 7 → ℕ := fun j => if j = 0 then 18 else 3

noncomputable def α0 : Fin 7 → ℝ := fun j => if j = 0 then 4 * π - 36 / 10 ^ 6 else 6 / 10 ^ 6

lemma side : AdmissibleSideData 2 μ0 := by
  refine ⟨le_refl 2, fun j => ?_, ?_⟩
  · unfold μ0
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_succ]
    simp [μ0, Fin.succ_ne_zero]
    norm_num

lemma adm : AdmissibleAreaVector μ0 (hyperbolicClosedSurfaceArea 2) α0 := by
  have hπ := Real.pi_gt_three
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · rw [show μ0 j = 18 from if_pos hj, show α0 j = 4 * π - 36 / 10 ^ 6 from if_pos hj]
      push_cast
      constructor <;> nlinarith
    · rw [show μ0 j = 3 from if_neg hj, show α0 j = 6 / 10 ^ 6 from if_neg hj]
      push_cast
      constructor <;> nlinarith
  · rw [Fin.sum_univ_succ]
    have hs : ∑ j : Fin 6, α0 j.succ = ∑ j : Fin 6, (6 / 10 ^ 6 : ℝ) :=
      Finset.sum_congr rfl (fun j _ => if_neg (Fin.succ_ne_zero j))
    rw [hs, show α0 0 = 4 * π - 36 / 10 ^ 6 from if_pos rfl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    unfold hyperbolicClosedSurfaceArea
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    ring

lemma psum : polygonPerimeterSum μ0 α0 =
    regularHyperbolicPolygonPerimeter 18 (4 * π - 36 / 10 ^ 6) +
      6 * regularHyperbolicPolygonPerimeter 3 (6 / 10 ^ 6) := by
  unfold polygonPerimeterSum
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin 6, regularHyperbolicPolygonPerimeter (μ0 j.succ) (α0 j.succ) =
      ∑ j : Fin 6, regularHyperbolicPolygonPerimeter 3 (6 / 10 ^ 6) :=
    Finset.sum_congr rfl (fun j _ => by
      rw [show μ0 j.succ = 3 from if_neg (Fin.succ_ne_zero j),
        show α0 j.succ = 6 / 10 ^ 6 from if_neg (Fin.succ_ne_zero j)])
  rw [hs, show μ0 0 = 18 from if_pos rfl, show α0 0 = 4 * π - 36 / 10 ^ 6 from if_pos rfl,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma contra (h : perimeterInfimum μ0 (hyperbolicClosedSurfaceArea 2) =
    rightAngledRegularHyperbolicPolygonPerimeter (8 * 2 - 4) 2) : False := by
  have hR := lemR
  have hT := lemT
  have hB := lemB
  have hN := num
  have hp := psum
  unfold perimeterInfimum at h
  by_cases hb : BddBelow {p : ℝ | ∃ α : Fin 7 → ℝ,
      AdmissibleAreaVector μ0 (hyperbolicClosedSurfaceArea 2) α ∧ p = polygonPerimeterSum μ0 α}
  · have := csInf_le hb (show polygonPerimeterSum μ0 α0 ∈ _ from ⟨α0, adm, rfl⟩)
    linarith
  · rw [Real.sInf_of_not_bddBelow hb] at h
    have : 0 < log (2.296 : ℝ) := Real.log_pos (by norm_num)
    linarith

end OMA.P_mo_136724

/-- Disproof: for g = 2 take an 18-gon of area 4π − 36·10⁻⁶ and six triangles of area 6·10⁻⁶; the perimeter sum is at most 36·log 1.7324 + 0.1116, strictly below the right-angled 12-gon perimeter 24·arcosh((1+√3)/2) ≥ 24·log 2.296, so the infimum is smaller (or 0 if the set were unbounded below). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136724.main) := by
  intro h
  exact OMA.P_mo_136724.contra
    (h (n := 7) 2 OMA.P_mo_136724.μ0 OMA.P_mo_136724.side ⟨_, OMA.P_mo_136724.adm⟩)
