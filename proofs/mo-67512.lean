import OMAStatements.S_mo_67512

namespace OMA.P_mo_67512
open OMA.S_mo_67512 WeierstrassCurve WeierstrassCurve.Affine

noncomputable def W0 : WeierstrassCurve ℝ := ⟨0, 0, 0, 1, 0⟩

lemma tt_iff {K : Type*} [Field K] [CharZero K] [DecidableEq K] (V : WeierstrassCurve K)
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0) (Q : V.toAffine.Point) :
    Q ∈ twoTorsion V ↔ Q = 0 ∨ ∃ x h, Q = Point.some x 0 h := by
  unfold twoTorsion
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    cases Q with
    | zero => left; rfl
    | some x y hxy =>
      right
      rw [Point.neg_some, Point.some.injEq] at h
      have hy : y = 0 := by
        have h' := h.2
        simp only [Affine.negY, h1, h3, zero_mul, sub_zero] at h'
        have h2 : (2 : K) * y = 0 := by linear_combination h'
        rcases mul_eq_zero.1 h2 with h2 | h2
        · exact absurd h2 two_ne_zero
        · exact h2
      subst hy
      exact ⟨x, hxy, rfl⟩
  · rintro (rfl | ⟨x, h, rfl⟩)
    · simp
    · rw [Point.neg_some, Point.some.injEq]
      simp [Affine.negY, h1, h3]

lemma eqn {K : Type*} [Field K] (V : WeierstrassCurve K)
    (h1 : V.a₁ = 0) (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) (h4 : V.a₄ = 1) (h6 : V.a₆ = 0)
    {x : K} (h : V.toAffine.Nonsingular x 0) : x ^ 3 + x = 0 := by
  have := (Affine.nonsingular_iff' x 0).1 h |>.1
  rw [Affine.equation_iff'] at this
  simp only [h1, h2, h3, h4, h6] at this
  linear_combination -this

lemma ns {K : Type*} [Field K] (V : WeierstrassCurve K)
    (h1 : V.a₁ = 0) (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) (h4 : V.a₄ = 1) (h6 : V.a₆ = 0)
    {x : K} (hx : x ^ 3 + x = 0) (hd : 3 * x ^ 2 + 1 ≠ 0) : V.toAffine.Nonsingular x 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  simp only [h1, h2, h3, h4, h6]
  refine ⟨by linear_combination -hx, Or.inl ?_⟩
  intro h
  apply hd
  linear_combination -h

lemma w1 : W0.a₁ = 0 := rfl
lemma w2 : W0.a₂ = 0 := rfl
lemma w3 : W0.a₃ = 0 := rfl
lemma w4 : W0.a₄ = 1 := rfl
lemma w6 : W0.a₆ = 0 := rfl

noncomputable abbrev Wc : WeierstrassCurve ℂ := W0.baseChange ℂ

lemma c1 : Wc.a₁ = 0 := by simp [Wc, WeierstrassCurve.baseChange, w1]
lemma c2 : Wc.a₂ = 0 := by simp [Wc, WeierstrassCurve.baseChange, w2]
lemma c3 : Wc.a₃ = 0 := by simp [Wc, WeierstrassCurve.baseChange, w3]
lemma c4 : Wc.a₄ = 1 := by simp [Wc, WeierstrassCurve.baseChange, w4]
lemma c6 : Wc.a₆ = 0 := by simp [Wc, WeierstrassCurve.baseChange, w6]

lemma hP0 : W0.toAffine.Nonsingular 0 0 := ns W0 w1 w2 w3 w4 w6 (by norm_num) (by norm_num)

lemma real_tt (Q : W0.toAffine.Point) (hQ : Q ∈ twoTorsion W0) :
    Q = 0 ∨ Q = Point.some 0 0 hP0 := by
  rcases (tt_iff W0 w1 w3 Q).1 hQ with h | ⟨x, h, rfl⟩
  · exact Or.inl h
  · right
    have hx := eqn W0 w1 w2 w3 w4 w6 h
    have : x = 0 := by
      have h' : x * (x ^ 2 + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 h' with h' | h'
      · exact h'
      · nlinarith [sq_nonneg x]
    subst this
    rfl

lemma hc0 : Wc.toAffine.Nonsingular 0 0 := ns Wc c1 c2 c3 c4 c6 (by norm_num) (by norm_num)
lemma hcI : Wc.toAffine.Nonsingular Complex.I 0 :=
  ns Wc c1 c2 c3 c4 c6 (by linear_combination (Complex.I) * Complex.I_sq)
    (by rw [Complex.I_sq]; norm_num)
lemma hcJ : Wc.toAffine.Nonsingular (-Complex.I) 0 :=
  ns Wc c1 c2 c3 c4 c6 (by linear_combination (-Complex.I) * Complex.I_sq)
    (by rw [neg_sq, Complex.I_sq]; norm_num)

lemma IJ_ne : Complex.I ≠ -Complex.I := by
  intro h
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination h
  simp at this

lemma sumIJ : (Point.some _ _ hcI : Wc.toAffine.Point) + Point.some _ _ hcJ = Point.some _ _ hc0 := by
  rw [Point.add_of_X_ne IJ_ne, Point.some.injEq]
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, Affine.slope_of_X_ne IJ_ne,
    c1, c2, c3]
  constructor <;> ring

lemma complex_tt (Q : Wc.toAffine.Point) (hQ : Q ∈ twoTorsion Wc) :
    Q = 0 ∨ Q = Point.some _ _ hc0 ∨ Q = Point.some _ _ hcI ∨ Q = Point.some _ _ hcJ := by
  rcases (tt_iff Wc c1 c3 Q).1 hQ with h | ⟨x, h, rfl⟩
  · exact Or.inl h
  · right
    have hx := eqn Wc c1 c2 c3 c4 c6 h
    have h' : x * ((x - Complex.I) * (x + Complex.I)) = 0 := by
      linear_combination hx - x * Complex.I_sq
    rcases mul_eq_zero.1 h' with h' | h'
    · subst h'; exact Or.inl rfl
    rcases mul_eq_zero.1 h' with h' | h'
    · obtain rfl : x = Complex.I := by linear_combination h'
      exact Or.inr (Or.inl rfl)
    · obtain rfl : x = -Complex.I := by linear_combination h'
      exact Or.inr (Or.inr rfl)

lemma memc {x : ℂ} (h : Wc.toAffine.Nonsingular x 0) : Point.some _ _ h ∈ twoTorsion Wc :=
  (tt_iff Wc c1 c3 _).2 (Or.inr ⟨x, h, rfl⟩)

lemma memr {x : ℝ} (h : W0.toAffine.Nonsingular x 0) : Point.some _ _ h ∈ twoTorsion W0 :=
  (tt_iff W0 w1 w3 _).2 (Or.inr ⟨x, h, rfl⟩)

noncomputable def gI : twoTorsion Wc := ⟨_, memc hcI⟩
noncomputable def gJ : twoTorsion Wc := ⟨_, memc hcJ⟩

lemma two_g (g : twoTorsion Wc) : (2 : ℕ) • g = 0 := by
  apply Subtype.ext
  have := g.2
  unfold twoTorsion at this
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this
  simpa using this

noncomputable def liftg (g : twoTorsion Wc) : ZMod 2 →+ twoTorsion Wc :=
  ZMod.lift 2 ⟨zmultiplesHom _ g, by
    simp only [zmultiplesHom_apply]
    rw [natCast_zsmul]
    exact two_g g⟩

lemma liftg_one (g : twoTorsion Wc) : liftg g 1 = g := by
  have : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp
  rw [this, liftg, ZMod.lift_coe]
  simp

noncomputable def F : ZMod 2 × ZMod 2 →+ twoTorsion Wc := AddMonoidHom.coprod (liftg gI) (liftg gJ)

lemma zm2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma F_bij : Function.Bijective F := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    simp only [F, AddMonoidHom.coprod_apply] at h
    rcases zm2 a with rfl | rfl <;> rcases zm2 b with rfl | rfl <;>
      simp only [map_zero, liftg_one, zero_add, add_zero] at h
    · rfl
    · exact absurd (congrArg Subtype.val h) (Point.some_ne_zero _)
    · exact absurd (congrArg Subtype.val h) (Point.some_ne_zero _)
    · have := congrArg Subtype.val h
      simp only [AddMemClass.coe_add, gI, gJ, sumIJ] at this
      exact absurd this (Point.some_ne_zero _)
  · rintro ⟨Q, hQ⟩
    rcases complex_tt Q hQ with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp; rfl⟩
    · refine ⟨(1, 1), Subtype.ext ?_⟩
      simp only [F, AddMonoidHom.coprod_apply, liftg_one, AddMemClass.coe_add, gI, gJ, sumIJ]
    · refine ⟨(1, 0), Subtype.ext ?_⟩
      simp only [F, AddMonoidHom.coprod_apply, liftg_one, map_zero, add_zero, gI]
    · refine ⟨(0, 1), Subtype.ext ?_⟩
      simp only [F, AddMonoidHom.coprod_apply, liftg_one, map_zero, zero_add, gJ]

instance ell : W0.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, W0]⟩

end OMA.P_mo_67512

open OMA.S_mo_67512 OMA.P_mo_67512 WeierstrassCurve WeierstrassCurve.Affine

/-- The curve y² = x³ + x: over ℝ its only nonzero 2-torsion point is (0,0) (x(x²+1)=0), while
over ℂ the points (0,0), (±i,0) give (ZMod 2)² via an explicit bijective homomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_67512.main := by
  refine ⟨W0, ell, ⟨Point.some _ _ hP0, ?_⟩, ?_, inferInstance, ?_, ⟨AddEquiv.ofBijective F F_bij⟩⟩
  · apply addOrderOf_eq_prime
    · have := memr hP0
      unfold twoTorsion at this
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this
      exact this
    · exact Point.some_ne_zero _
  · rintro ⟨e⟩
    have key : ∀ p : ZMod 2 × ZMod 2, p ≠ 0 → (e p).val = Point.some _ _ hP0 := by
      intro p hp
      rcases real_tt _ (e p).2 with h | h
      · exfalso
        apply hp
        apply e.injective
        rw [map_zero]
        exact Subtype.ext h
      · exact h
    have h1 := key (1, 0) (by decide)
    have h2 := key (0, 1) (by decide)
    have : e (1, 0) = e (0, 1) := Subtype.ext (h1.trans h2.symm)
    exact absurd (e.injective this) (by decide)
  · exact @Algebra.Etale.mk ℝ ℂ _ _ _ (Algebra.FormallyEtale.of_isSeparable ℝ ℂ)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
