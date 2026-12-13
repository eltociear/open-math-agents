import OMAStatements.S_mo_360798
import Mathlib

namespace OMA.P_mo_360798
open OMA.S_mo_360798

lemma inC (E2 D : DivClass) (μ : ℚ) (h1 : 0 < E2.1) (hμ : E2.2 = μ * E2.1) :
    InCone classF E2 D ↔ 0 ≤ D.1 ∧ μ * D.1 ≤ D.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [classAdd, classScale, classF]
    have := mul_nonneg hb h1.le
    constructor
    · linarith
    · rw [hμ]; linarith
  · rintro ⟨h0, h2⟩
    refine ⟨D.2 - μ * D.1, D.1 / E2.1, by linarith, div_nonneg h0 h1.le, ?_⟩
    have hne : E2.1 ≠ 0 := h1.ne'
    refine Prod.ext ?_ ?_
    · simp only [classAdd, classScale, classF]
      field_simp
      ring
    · simp only [classAdd, classScale, classF]
      rw [hμ]
      field_simp
      ring

lemma inSC (E2 D : DivClass) (μ : ℚ) (h1 : 0 < E2.1) (hμ : E2.2 = μ * E2.1) :
    InStrictCone classF E2 D ↔ 0 < D.1 ∧ μ * D.1 < D.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [classAdd, classScale, classF]
    have := mul_pos hb h1
    constructor
    · linarith
    · rw [hμ]; linarith
  · rintro ⟨h0, h2⟩
    refine ⟨D.2 - μ * D.1, D.1 / E2.1, by linarith, div_pos h0 h1, ?_⟩
    have hne : E2.1 ≠ 0 := h1.ne'
    refine Prod.ext ?_ ?_
    · simp only [classAdd, classScale, classF]
      field_simp
      ring
    · simp only [classAdd, classScale, classF]
      rw [hμ]
      field_simp
      ring

lemma dualC (d μ : ℚ) (K : DivClass → Prop)
    (hK : ∀ E, K E ↔ 0 ≤ E.1 ∧ μ * E.1 ≤ E.2) (D : DivClass) :
    DualCone d K D ↔ 0 ≤ D.1 ∧ (-(d / 2) - μ) * D.1 ≤ D.2 := by
  constructor
  · intro H
    have a := H (0, 1) ((hK _).2 ⟨le_refl _, by simp⟩)
    have b := H (1, μ) ((hK _).2 ⟨by simp, by simp⟩)
    simp only [inter] at a b
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ E hE
    obtain ⟨e0, e1⟩ := (hK E).1 hE
    simp only [inter]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 e1), mul_nonneg e0 (sub_nonneg.2 h1)]

lemma sdualC (d μ : ℚ) (K : DivClass → Prop)
    (hK : ∀ E, K E ↔ 0 ≤ E.1 ∧ μ * E.1 ≤ E.2) (D : DivClass) :
    StrictDualCone d K D ↔ 0 < D.1 ∧ (-(d / 2) - μ) * D.1 < D.2 := by
  constructor
  · intro H
    have a := H (0, 1) ((hK _).2 ⟨le_refl _, by simp⟩) (by simp)
    have b := H (1, μ) ((hK _).2 ⟨by simp, by simp⟩) (by simp)
    simp only [inter] at a b
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ E hE hne
    obtain ⟨e0, e1⟩ := (hK E).1 hE
    rcases e0.eq_or_lt with hX | hX
    · have hX' : E.1 = 0 := hX.symm
      rw [hX', mul_zero] at e1
      have hY : 0 < E.2 := lt_of_le_of_ne e1 (fun h => hne (Prod.ext hX' h.symm))
      simp only [inter, hX']
      nlinarith [mul_pos h0 hY]
    · simp only [inter]
      nlinarith [mul_nonneg h0.le (sub_nonneg.2 e1), mul_pos hX (sub_pos.2 h1)]

lemma rayC (μ : ℚ) (D : DivClass) : InCone classF (ray μ) D ↔ 0 ≤ D.1 ∧ μ * D.1 ≤ D.2 :=
  inC (ray μ) D μ (by norm_num [ray]) (by simp [ray])

lemma raySC (μ : ℚ) (D : DivClass) :
    InStrictCone classF (ray μ) D ↔ 0 < D.1 ∧ μ * D.1 < D.2 :=
  inSC (ray μ) D μ (by norm_num [ray]) (by simp [ray])

lemma dualRay (d μ : ℚ) (D : DivClass) :
    DualCone d (InCone classF (ray μ)) D ↔ 0 ≤ D.1 ∧ (-(d / 2) - μ) * D.1 ≤ D.2 :=
  dualC d μ _ (rayC μ) D

lemma sdualRay (d μ : ℚ) (D : DivClass) :
    StrictDualCone d (InCone classF (ray μ)) D ↔ 0 < D.1 ∧ (-(d / 2) - μ) * D.1 < D.2 :=
  sdualC d μ _ (rayC μ) D

lemma posC (d : ℚ) (D : DivClass) : PosCone d D ↔ 0 ≤ D.1 ∧ -(d / 4) * D.1 ≤ D.2 := by
  simp only [PosCone, selfInter, inter, classF, ray]
  constructor
  · rintro ⟨a, b, c⟩
    have h0 : 0 ≤ D.1 := by linarith
    refine ⟨h0, ?_⟩
    by_contra hlt
    push Not at hlt
    rcases h0.eq_or_lt with h | h
    · rw [← h] at hlt b
      linarith
    · nlinarith [mul_pos h (sub_pos.2 hlt)]
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith, by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]⟩

lemma negSelf (d x y : ℚ) (hx : 0 < x) (h : d * x * x + 2 * x * y + 2 * y * x < 0) :
    d * x + 4 * y < 0 := by
  by_contra h'
  push Not at h'
  nlinarith [mul_nonneg hx.le h']

lemma part1 (d μ : ℚ) :
      inter d (ray (dualSlope d μ)) (ray μ) = 0 ∧
      (∀ D : DivClass,
        DualCone d (InCone classF (ray μ)) D ↔
          InCone classF (ray (dualSlope d μ)) D) ∧
      (∀ D : DivClass,
        StrictDualCone d (InCone classF (ray μ)) D ↔
          InStrictCone classF (ray (dualSlope d μ)) D) := by
  refine ⟨by simp only [inter, ray, dualSlope]; ring, fun D => ?_, fun D => ?_⟩
  · rw [dualRay, rayC]
    exact Iff.rfl
  · rw [sdualRay, raySC]
    exact Iff.rfl

lemma part2 (d : ℚ) :
      (∀ E₁ E₂ : DivClass,
        0 < inter d E₁ classF → 0 < inter d E₂ classF →
        selfInter d E₁ < 0 → selfInter d E₂ < 0 →
        inter d E₁ E₂ < 0) ∧
      (∀ E₀ : DivClass,
        0 < inter d E₀ classF → selfInter d E₀ < 0 →
        let μ₀ := E₀.2 / E₀.1
        μ₀ < -(d / 4) ∧
        -(d / 4) < dualSlope d μ₀ ∧
        0 < selfInter d (ray (dualSlope d μ₀)) ∧
        (∀ E : DivClass,
          0 < inter d E classF → 0 ≤ inter d E E₀ →
          InCone classF (ray (dualSlope d μ₀)) E ∧
          InCone classF (ray μ₀) E)) := by
  constructor
  · intro E₁ E₂ h1 h2 s1 s2
    simp only [inter, selfInter, classF] at h1 h2 s1 s2
    have x1 : 0 < E₁.1 := by linarith
    have x2 : 0 < E₂.1 := by linarith
    have t1 := negSelf d _ _ x1 s1
    have t2 := negSelf d _ _ x2 s2
    simp only [inter]
    nlinarith [mul_neg_of_pos_of_neg x1 t2, mul_neg_of_pos_of_neg x2 t1]
  · intro E₀ h0 s0
    dsimp only
    simp only [inter, selfInter, classF] at h0 s0
    have x0 : 0 < E₀.1 := by linarith
    have t0 := negSelf d _ _ x0 s0
    obtain ⟨m, hm⟩ : ∃ m, m = E₀.2 / E₀.1 := ⟨_, rfl⟩
    rw [← hm]
    have hy : E₀.2 = m * E₀.1 := by rw [hm]; field_simp
    rw [hy] at t0
    have hm4 : m < -(d / 4) := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg x0.le (sub_nonneg.2 hc)]
    refine ⟨hm4, by unfold dualSlope; linarith,
      by simp only [selfInter, inter, ray, dualSlope]; linarith, ?_⟩
    intro E hE hE0
    simp only [inter, classF] at hE hE0
    rw [hy] at hE0
    have hX : 0 < E.1 := by linarith
    have key : 0 ≤ d * E.1 + 2 * E.1 * m + 2 * E.2 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_neg_of_pos_of_neg x0 hc]
    rw [rayC, rayC]
    unfold dualSlope
    refine ⟨⟨hX.le, by linarith⟩, hX.le, ?_⟩
    nlinarith [mul_pos hX (by linarith : (0:ℚ) < -(d / 2) - m - m)]

lemma part3 (d : ℚ) :
      (∀ D : DivClass, PosCone d D ↔ InCone classF (ray (-(d / 4))) D) ∧
      (∀ D : DivClass, DualCone d (PosCone d) D ↔ PosCone d D) ∧
      (∀ F' : DivClass,
        0 < inter d F' classF → selfInter d F' = 0 →
        F' = classScale F'.1 (ray (-(d / 4))) ∧
        (∀ D : DivClass, InCone classF F' D ↔ PosCone d D) ∧
        (∀ D : DivClass, DualCone d (InCone classF F') D ↔ PosCone d D)) := by
  refine ⟨fun D => ?_, fun D => ?_, ?_⟩
  · rw [posC, rayC]
  · rw [dualC d (-(d / 4)) _ (posC d), posC]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
  · intro F' hF hs
    simp only [inter, selfInter, classF] at hF hs
    have hx : 0 < F'.1 := by linarith
    have hprod : F'.1 * (d * F'.1 + 4 * F'.2) = 0 := by linarith
    have hy : F'.2 = -(d / 4) * F'.1 := by
      rcases mul_eq_zero.1 hprod with h | h
      · linarith
      · linarith
    refine ⟨Prod.ext ?_ ?_, fun D => ?_, fun D => ?_⟩
    · show F'.1 = F'.1 * 1
      ring
    · show F'.2 = F'.1 * (-(d / 4))
      rw [hy]; ring
    · rw [inC F' D (-(d / 4)) hx hy, posC]
    · rw [dualC d (-(d / 4)) _ (fun E => inC F' E (-(d / 4)) hx hy), posC]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩

lemma part4 (d μ : ℚ) :
      ((∀ E : DivClass, InCone classF (ray μ) E → 0 ≤ selfInter d E) ↔
        -(d / 4) ≤ μ) ∧
      (-(d / 4) ≤ μ →
        (∀ D : DivClass, InCone classF (ray μ) D → PosCone d D) ∧
        (∀ D : DivClass, PosCone d D → DualCone d (InCone classF (ray μ)) D)) := by
  refine ⟨⟨fun H => ?_, fun h E hE => ?_⟩, fun h => ⟨fun D hD => ?_, fun D hD => ?_⟩⟩
  · have := H (1, μ) ((rayC μ _).2 ⟨by simp, by simp⟩)
    simp only [selfInter, inter] at this
    linarith
  · obtain ⟨e0, e1⟩ := (rayC μ E).1 hE
    simp only [selfInter, inter]
    nlinarith [mul_nonneg e0 (sub_nonneg.2 e1),
      mul_nonneg (mul_nonneg e0 e0) (by linarith : (0:ℚ) ≤ d + 4 * μ)]
  · rw [posC]
    obtain ⟨e0, e1⟩ := (rayC μ D).1 hD
    exact ⟨e0, by nlinarith [mul_nonneg e0 (by linarith : (0:ℚ) ≤ μ + d / 4)]⟩
  · rw [dualRay]
    obtain ⟨e0, e1⟩ := (posC d D).1 hD
    exact ⟨e0, by nlinarith [mul_nonneg e0 (by linarith : (0:ℚ) ≤ μ + d / 4)]⟩

lemma part5 (d μ : ℚ) :
      (DualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) ≤ μ) ∧
      (StrictDualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) < μ) ∧
      (d ≤ 0 → μ ≤ -(d / 4) →
        ¬ StrictDualCone d (InCone classF (ray μ)) classAntiK) := by
  refine ⟨?_, ?_, fun hd hμ H => ?_⟩
  · rw [dualRay]
    simp only [classAntiK]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact ⟨by norm_num, by linarith⟩
  · rw [sdualRay]
    simp only [classAntiK]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact ⟨by norm_num, by linarith⟩
  · rw [sdualRay] at H
    simp only [classAntiK] at H
    linarith [H.2]

lemma part6a (e : ℕ) :
        let C₀ := hirzebruchSection e
        inter 8 C₀ classF = 1 ∧
        selfInter 8 C₀ = -(e : Rat) ∧
        inter 8 C₀ classAntiK = 2 - (e : Rat) ∧
        (∀ D : DivClass,
          DualCone 8 (InCone classF C₀) D ↔
            InCone classF (classAdd C₀ (classScale (e : Rat) classF)) D) ∧
        (DualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 2) ∧
        (StrictDualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 1) := by
  dsimp only
  have hC : ∀ E, InCone classF (hirzebruchSection e) E ↔ 0 ≤ E.1 ∧ (-2 - (e : ℚ)) * E.1 ≤ E.2 :=
    fun E => inC _ E (-2 - (e : ℚ)) (by norm_num [hirzebruchSection])
      (by simp only [hirzebruchSection]; ring)
  refine ⟨by simp only [inter, hirzebruchSection, classF]; ring,
    by simp only [selfInter, inter, hirzebruchSection]; ring,
    by simp only [inter, hirzebruchSection, classAntiK]; ring, fun D => ?_, ?_, ?_⟩
  · rw [dualC 8 (-2 - (e : ℚ)) _ hC,
      inC (classAdd (hirzebruchSection e) (classScale (e : ℚ) classF)) D (-2 + (e : ℚ))
        (by norm_num [classAdd, hirzebruchSection, classScale, classF])
        (by simp only [classAdd, hirzebruchSection, classScale, classF]; ring)]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
  · rw [dualC 8 (-2 - (e : ℚ)) _ hC]
    simp only [classAntiK]
    constructor
    · rintro ⟨_, h⟩
      have : (e : ℚ) ≤ 2 := by linarith
      exact_mod_cast this
    · intro h
      have : (e : ℚ) ≤ 2 := by exact_mod_cast h
      exact ⟨by norm_num, by linarith⟩
  · rw [sdualC 8 (-2 - (e : ℚ)) _ hC]
    simp only [classAntiK]
    constructor
    · rintro ⟨_, h⟩
      have h2 : (e : ℚ) < 2 := by linarith
      have h3 : e < 2 := by exact_mod_cast h2
      omega
    · intro h
      have : (e : ℚ) ≤ 1 := by exact_mod_cast h
      exact ⟨by norm_num, by linarith⟩

lemma dp (d : ℚ) (F' : DivClass) (μ : ℚ) (hx : 0 < F'.1) (hy : F'.2 = μ * F'.1)
    (hself : selfInter d F' = 0) (hK : inter d F' classAntiK = 2)
    (hμ : -(d / 2) - μ = μ) (hneg : μ < 0) :
        selfInter d F' = 0 ∧
        inter d F' classAntiK = 2 ∧
        0 < inter d F' classF ∧
        (∀ D : DivClass,
          DualCone d (InCone classF F') D ↔ InCone classF F' D) ∧
        StrictDualCone d (InCone classF F') classAntiK := by
  refine ⟨hself, hK, by simp only [inter, classF]; linarith, fun D => ?_, ?_⟩
  · rw [dualC d μ _ (fun E => inC F' E μ hx hy), inC F' D μ hx hy, hμ]
  · rw [sdualC d μ _ (fun E => inC F' E μ hx hy), hμ]
    simp only [classAntiK]
    exact ⟨by norm_num, by linarith⟩

end OMA.P_mo_360798

/-- Every cone `Cone(F, E)` with `E.1 > 0` is `{x ≥ 0, y ≥ μ x}`, its dual is the same shape with slope `-(d/2) - μ`; all clauses then reduce to (non)linear rational arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_360798.main := by
  refine ⟨OMA.P_mo_360798.part1, OMA.P_mo_360798.part2, OMA.P_mo_360798.part3,
    OMA.P_mo_360798.part4, OMA.P_mo_360798.part5, OMA.P_mo_360798.part6a, ?_⟩
  rintro p (rfl | rfl | rfl)
  · exact OMA.P_mo_360798.dp 4 (1, -1) (-1) (by norm_num) (by norm_num)
      (by norm_num [OMA.S_mo_360798.selfInter, OMA.S_mo_360798.inter])
      (by norm_num [OMA.S_mo_360798.inter, OMA.S_mo_360798.classAntiK]) (by norm_num) (by norm_num)
  · exact OMA.P_mo_360798.dp 2 (2, -1) (-1 / 2) (by norm_num) (by norm_num)
      (by norm_num [OMA.S_mo_360798.selfInter, OMA.S_mo_360798.inter])
      (by norm_num [OMA.S_mo_360798.inter, OMA.S_mo_360798.classAntiK]) (by norm_num) (by norm_num)
  · exact OMA.P_mo_360798.dp 1 (4, -1) (-1 / 4) (by norm_num) (by norm_num)
      (by norm_num [OMA.S_mo_360798.selfInter, OMA.S_mo_360798.inter])
      (by norm_num [OMA.S_mo_360798.inter, OMA.S_mo_360798.classAntiK]) (by norm_num) (by norm_num)
