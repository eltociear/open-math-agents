import OMAStatements.S_mo_189282

namespace OMA.P_mo_189282
open OMA.S_mo_189282 MvPolynomial

theorem p1 (f : MvPolynomial (Fin 3) ℝ) (hne : (zeroSet f).Nonempty) (hc : IsCompact (zeroSet f))
    (x : Fin 3 → ℝ) (hx : x ∉ zeroSet f) :
    ∃ y₀ ∈ zeroSet f, (∀ y ∈ zeroSet f, sqDist x y₀ ≤ sqDist x y) ∧ 0 < sqDist x y₀ := by
  have hcont : Continuous (sqDist x) := by unfold sqDist; fun_prop
  obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  refine ⟨y₀, hy₀, fun y hy => isMinOn_iff.mp hmin y hy, ?_⟩
  have hne' : y₀ ≠ x := fun h => hx (h ▸ hy₀)
  by_contra hnp
  have h0 : sqDist x y₀ = 0 :=
    le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simp only [sqDist] at h0
  apply hne'
  funext i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y₀ i - x i))).mp h0 i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)

theorem hasStrict_aeval (p : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    HasStrictFDerivAt (fun z : Fin 3 → ℝ => MvPolynomial.aeval z p)
      (∑ i, (MvPolynomial.aeval y (MvPolynomial.pderiv i p)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const a y
  | add p q hp hq =>
    have h3 := hp.add hq
    have hfun : (fun z : Fin 3 → ℝ => MvPolynomial.aeval z (p + q)) =
        fun z => MvPolynomial.aeval z p + MvPolynomial.aeval z q := by funext z; simp
    rw [hfun]
    refine h3.congr_fderiv ?_
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h3 := hp.mul (hasStrictFDerivAt_apply n y)
    have hfun : (fun z : Fin 3 → ℝ => MvPolynomial.aeval z (p * X n)) =
        fun z => MvPolynomial.aeval z p * z n := by funext z; simp
    rw [hfun]
    refine h3.congr_fderiv ?_
    ext v
    simp only [Derivation.leibniz, Fin.sum_univ_three]
    fin_cases n <;> simp <;> ring

theorem hasStrict_sq (x y : Fin 3 → ℝ) :
    HasStrictFDerivAt (sqDist x)
      (∑ i, (2 * (y i - x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasStrictFDerivAt (fun z : Fin 3 → ℝ => (z i - x i) ^ 2)
        ((2 * (y i - x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := by
    intro i _
    have h2 := ((hasStrictFDerivAt_apply (𝕜 := ℝ) i y).sub_const (x i)).pow 2
    refine h2.congr_fderiv ?_
    ext v
    simp
  have h3 := HasStrictFDerivAt.sum h
  have hfun : sqDist x = fun z => ∑ i, (z i - x i) ^ 2 := by funext z; simp [sqDist]
  rw [hfun]
  exact h3

theorem p2 (f : MvPolynomial (Fin 3) ℝ) (x y₀ : Fin 3 → ℝ) (hy : y₀ ∈ zeroSet f)
    (hmin : IsLocalMinOn (sqDist x) (zeroSet f) y₀) (hg : polyGrad f y₀ ≠ 0) :
    ∃ lam : ℝ, ∀ i : Fin 3, y₀ i - x i = lam * polyGrad f y₀ i := by
  have hy0 : MvPolynomial.aeval y₀ f = 0 := hy
  have hset : zeroSet f = {z | MvPolynomial.aeval z f = MvPolynomial.aeval y₀ f} := by
    ext z
    show MvPolynomial.aeval z f = 0 ↔ MvPolynomial.aeval z f = MvPolynomial.aeval y₀ f
    rw [hy0]
  rw [hset] at hmin
  obtain ⟨a, b, hab, h⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d
    (Or.inl hmin) (hasStrict_aeval f y₀) (hasStrict_sq x y₀)
  have key : ∀ i, a * polyGrad f y₀ i + b * (2 * (y₀ i - x i)) = 0 := by
    intro i
    have h1 := DFunLike.congr_fun h (Pi.single i 1)
    simpa [polyGrad, Pi.single_apply] using h1
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := by
      rintro rfl
      exact hab (by simp [hb])
    apply hg
    funext i
    have h1 := key i
    rw [hb] at h1
    simp only [zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha
  refine ⟨-a / (2 * b), fun i => ?_⟩
  have h1 := key i
  field_simp
  linarith

theorem mem_sphere (y : Fin 3 → ℝ) :
    y ∈ zeroSet spherePoly ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  simp [zeroSet, spherePoly, sub_eq_zero]

theorem grad_sphere (y : Fin 3 → ℝ) (i : Fin 3) : polyGrad spherePoly y i = 2 * y i := by
  fin_cases i <;> simp [polyGrad, spherePoly, Derivation.leibniz_pow]

theorem sphere_compact : IsCompact (zeroSet spherePoly) := by
  have hs : zeroSet spherePoly = {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1} :=
    Set.ext mem_sphere
  rw [hs]
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro y hy i _
    have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy
    have h0 := sq_nonneg (y 0)
    have h1 := sq_nonneg (y 1)
    have h2 := sq_nonneg (y 2)
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hi : y i ^ 2 ≤ 1 := by rcases hcase with rfl | rfl | rfl <;> linarith
    exact ⟨by nlinarith, by nlinarith⟩

theorem sphere_core (x : Fin 3 → ℝ) (r : ℝ) (hr0 : 0 < r)
    (hr : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :
    (fun i => x i / r) ≠ (fun i => -x i / r) ∧
    {y ∈ zeroSet spherePoly |
      ∃ lam : ℝ, ∀ i : Fin 3, y i - x i = lam * polyGrad spherePoly y i} =
        {(fun i => x i / r), (fun i => -x i / r)} ∧
    (∀ y ∈ zeroSet spherePoly, sqDist x (fun i => x i / r) ≤ sqDist x y ∧
      sqDist x y ≤ sqDist x (fun i => -x i / r)) ∧
    (∀ y ∈ zeroSet spherePoly, sqDist x y = sqDist x (fun i => x i / r) → y = (fun i => x i / r)) := by
  have hrne : r ≠ 0 := hr0.ne'
  have hPos : sqDist x (fun i => x i / r) = (1 - r) ^ 2 := by
    simp only [sqDist, Fin.sum_univ_three]
    calc (x 0 / r - x 0) ^ 2 + (x 1 / r - x 1) ^ 2 + (x 2 / r - x 2) ^ 2
        = (1 - r) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / r ^ 2 := by field_simp
      _ = (1 - r) ^ 2 := by rw [← hr]; field_simp
  have hNeg : sqDist x (fun i => -x i / r) = (1 + r) ^ 2 := by
    simp only [sqDist, Fin.sum_univ_three]
    calc (-x 0 / r - x 0) ^ 2 + (-x 1 / r - x 1) ^ 2 + (-x 2 / r - x 2) ^ 2
        = (1 + r) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / r ^ 2 := by field_simp; ring
      _ = (1 + r) ^ 2 := by rw [← hr]; field_simp
  have hGen : ∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
      sqDist x y = 1 + r ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
    intro y hy
    simp only [sqDist, Fin.sum_univ_three]
    linear_combination hy - hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have e : ∀ i, x i = 0 := by
      intro i
      have h1 : x i / r = -x i / r := congrFun h i
      rw [div_eq_div_iff hrne hrne] at h1
      have h2 : x i * r = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right hrne
    rw [e 0, e 1, e 2] at hr
    have : r ^ 2 = 0 := by simpa using hr
    exact hrne (pow_eq_zero_iff two_ne_zero |>.mp this)
  · ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_sphere, grad_sphere]
    constructor
    · rintro ⟨hy, lam, hl⟩
      have hx0 : x 0 = (1 - 2 * lam) * y 0 := by linarith [hl 0]
      have hx1 : x 1 = (1 - 2 * lam) * y 1 := by linarith [hl 1]
      have hx2 : x 2 = (1 - 2 * lam) * y 2 := by linarith [hl 2]
      have hc : (1 - 2 * lam) ^ 2 = r ^ 2 := by
        rw [hr, hx0, hx1, hx2]
        linear_combination (-(1 - 2 * lam) ^ 2) * hy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h | h
      · left
        funext i
        rw [h] at hx0 hx1 hx2
        fin_cases i
        · simp only [Fin.zero_eta]; rw [hx0]; field_simp
        · simp only [Fin.mk_one]; rw [hx1]; field_simp
        · simp only [Fin.reduceFinMk]; rw [hx2]; field_simp
      · right
        funext i
        rw [h] at hx0 hx1 hx2
        fin_cases i
        · simp only [Fin.zero_eta]; rw [hx0]; field_simp
        · simp only [Fin.mk_one]; rw [hx1]; field_simp
        · simp only [Fin.reduceFinMk]; rw [hx2]; field_simp
    · rintro (rfl | rfl)
      · refine ⟨?_, (1 - r) / 2, fun i => ?_⟩
        · have : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 + (x 2 / r) ^ 2
              = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / r ^ 2 := by field_simp
          rw [this, ← hr]; field_simp
        · field_simp
      · refine ⟨?_, (1 + r) / 2, fun i => ?_⟩
        · have : (-x 0 / r) ^ 2 + (-x 1 / r) ^ 2 + (-x 2 / r) ^ 2
              = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / r ^ 2 := by field_simp
          rw [this, ← hr]; field_simp
        · field_simp; ring
  · intro y hy
    rw [mem_sphere] at hy
    rw [hPos, hNeg, hGen y hy]
    constructor
    · nlinarith [sq_nonneg (x 0 - r * y 0), sq_nonneg (x 1 - r * y 1), sq_nonneg (x 2 - r * y 2)]
    · nlinarith [sq_nonneg (x 0 + r * y 0), sq_nonneg (x 1 + r * y 1), sq_nonneg (x 2 + r * y 2)]
  · intro y hy heq
    rw [mem_sphere] at hy
    rw [hPos, hGen y hy] at heq
    have hd : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = r := by linarith
    have hE : (r * y 0 - x 0) ^ 2 + (r * y 1 - x 1) ^ 2 + (r * y 2 - x 2) ^ 2 = 0 := by
      linear_combination r ^ 2 * hy - hr - 2 * r * hd
    have h0 : (r * y 0 - x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (r * y 0 - x 0), sq_nonneg (r * y 1 - x 1), sq_nonneg (r * y 2 - x 2)]
    have h1 : (r * y 1 - x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (r * y 0 - x 0), sq_nonneg (r * y 1 - x 1), sq_nonneg (r * y 2 - x 2)]
    have h2 : (r * y 2 - x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (r * y 0 - x 0), sq_nonneg (r * y 1 - x 1), sq_nonneg (r * y 2 - x 2)]
    have g0 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
    have g1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
    have g2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
    funext i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [← g0]; field_simp
    · simp only [Fin.mk_one]; rw [← g1]; field_simp
    · simp only [Fin.reduceFinMk]; rw [← g2]; field_simp

theorem p3 : IsCompact (zeroSet spherePoly) ∧
      (zeroSet spherePoly).Nonempty ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 →
        let r : ℝ := Real.sqrt (sqDist 0 x)
        let yPos : Fin 3 → ℝ := fun i => x i / r
        let yNeg : Fin 3 → ℝ := fun i => -x i / r
        yPos ≠ yNeg ∧
        {y ∈ zeroSet spherePoly |
          ∃ lam : ℝ, ∀ i : Fin 3, y i - x i = lam * polyGrad spherePoly y i} = {yPos, yNeg} ∧
        (∀ y ∈ zeroSet spherePoly, sqDist x yPos ≤ sqDist x y ∧ sqDist x y ≤ sqDist x yNeg) ∧
        (∀ y ∈ zeroSet spherePoly, sqDist x y = sqDist x yPos → y = yPos)) ∧
      (∀ y ∈ zeroSet spherePoly, sqDist 0 y = 1) := by
  refine ⟨sphere_compact, ⟨fun i => if i = 0 then 1 else 0, by rw [mem_sphere]; simp⟩, ?_, ?_⟩
  · intro x hx
    have hsq : sqDist 0 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [sqDist, Fin.sum_univ_three]
    have hpos : 0 < sqDist 0 x := by
      rw [hsq]
      by_contra hn
      apply hx
      have h0 := sq_nonneg (x 0)
      have h1 := sq_nonneg (x 1)
      have h2 := sq_nonneg (x 2)
      funext i
      have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      have : x i ^ 2 = 0 := by rcases hcase with rfl | rfl | rfl <;> linarith
      simpa using this
    exact sphere_core x (Real.sqrt (sqDist 0 x)) (Real.sqrt_pos.mpr hpos)
      (by rw [Real.sq_sqrt hpos.le, hsq])
  · intro y hy
    rw [mem_sphere] at hy
    simp only [sqDist, Fin.sum_univ_three, Pi.zero_apply, sub_zero]
    exact hy

theorem mem_ell (a y : Fin 3 → ℝ) :
    y ∈ zeroSet (ellipsoidPoly a) ↔ a 0 * y 0 ^ 2 + a 1 * y 1 ^ 2 + a 2 * y 2 ^ 2 = 1 := by
  simp [zeroSet, ellipsoidPoly, Fin.sum_univ_three, sub_eq_zero]

theorem grad_ell (a y : Fin 3 → ℝ) (i : Fin 3) :
    polyGrad (ellipsoidPoly a) y i = 2 * a i * y i := by
  fin_cases i <;>
    simp [polyGrad, ellipsoidPoly, Fin.sum_univ_three, Derivation.leibniz_pow] <;>
    ring

theorem lin_deg (c : ℝ) (hc : c ≠ 0) :
    ((1 : Polynomial ℝ) - Polynomial.C c * Polynomial.X).natDegree = 1 := by
  have h : (1 : Polynomial ℝ) - Polynomial.C c * Polynomial.X =
      Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
    rw [Polynomial.C_neg, Polynomial.C_1]; ring
  rw [h]
  exact Polynomial.natDegree_linear (neg_ne_zero.mpr hc)

theorem sec_deg (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) : (secularPoly a x).natDegree = 6 := by
  have hne : ∀ j : Fin 3, (2 * a j) ≠ 0 := fun j => by have := ha j; positivity
  have hP : ∀ j : Fin 3,
      (((1 : Polynomial ℝ) - Polynomial.C (2 * a j) * Polynomial.X) ^ 2).natDegree = 2 := by
    intro j
    rw [Polynomial.natDegree_pow, lin_deg _ (hne j)]
  have hP0 : ∀ j : Fin 3,
      ((1 : Polynomial ℝ) - Polynomial.C (2 * a j) * Polynomial.X) ^ 2 ≠ 0 := by
    intro j h
    have := hP j
    rw [h] at this
    simp at this
  have hprod : ∀ s : Finset (Fin 3),
      (∏ j ∈ s, ((1 : Polynomial ℝ) - Polynomial.C (2 * a j) * Polynomial.X) ^ 2).natDegree
        = 2 * s.card := by
    intro s
    rw [Polynomial.natDegree_prod _ _ (fun j _ => hP0 j), Finset.sum_congr rfl (fun j _ => hP j),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hS : (∑ i : Fin 3, Polynomial.C (a i * x i ^ 2) *
      ∏ j ∈ Finset.univ.erase i,
        ((1 : Polynomial ℝ) - Polynomial.C (2 * a j) * Polynomial.X) ^ 2).natDegree ≤ 4 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [hprod]
    simp
  have hPi := hprod Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hPi
  unfold secularPoly
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by rw [hPi]; omega), hPi]

theorem sec_eval (a x : Fin 3 → ℝ) (lam : ℝ) :
    (secularPoly a x).eval lam =
      a 0 * x 0 ^ 2 * ((1 - 2 * a 1 * lam) ^ 2 * (1 - 2 * a 2 * lam) ^ 2) +
      a 1 * x 1 ^ 2 * ((1 - 2 * a 0 * lam) ^ 2 * (1 - 2 * a 2 * lam) ^ 2) +
      a 2 * x 2 ^ 2 * ((1 - 2 * a 0 * lam) ^ 2 * (1 - 2 * a 1 * lam) ^ 2) -
      (1 - 2 * a 0 * lam) ^ 2 * (1 - 2 * a 1 * lam) ^ 2 * (1 - 2 * a 2 * lam) ^ 2 := by
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp [secularPoly, Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2]

theorem p4 (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (secularPoly a x).natDegree = 6 ∧
      (∀ y ∈ zeroSet (ellipsoidPoly a), ∀ lam : ℝ,
        (∀ i : Fin 3, y i - x i = lam * polyGrad (ellipsoidPoly a) y i) →
        (secularPoly a x).eval lam = 0 ∧
        ((∀ i, x i ≠ 0) →
          ∀ i : Fin 3, 1 - 2 * lam * a i ≠ 0 ∧ y i = x i / (1 - 2 * lam * a i))) := by
  refine ⟨sec_deg a x ha, ?_⟩
  intro y hy lam hl
  rw [mem_ell] at hy
  simp only [grad_ell] at hl
  have hx : ∀ i, x i = y i * (1 - 2 * lam * a i) := by
    intro i
    linarith [hl i]
  constructor
  · rw [sec_eval, hx 0, hx 1, hx 2]
    linear_combination
      ((1 - 2 * a 0 * lam) ^ 2 * (1 - 2 * a 1 * lam) ^ 2 * (1 - 2 * a 2 * lam) ^ 2) * hy
  · intro hxne i
    have hu : 1 - 2 * lam * a i ≠ 0 := by
      intro h
      apply hxne i
      rw [hx i, h, mul_zero]
    refine ⟨hu, ?_⟩
    rw [hx i]
    field_simp

end OMA.P_mo_189282

open OMA.S_mo_189282 OMA.P_mo_189282 in
/-- Compactness gives the minimizer; the Lagrange multiplier theorem with the strict derivative of polynomial evaluation gives the critical equation; the sphere and ellipsoid cases are explicit algebra (Cauchy-Schwarz via squares, degree count of the secular polynomial). -/
theorem OMA.solution : type_of% @OMA.S_mo_189282.main :=
  ⟨p1, p2, p3, p4⟩
