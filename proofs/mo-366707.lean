import OMAStatements.S_mo_366707
import Mathlib



namespace OMA.Sol366707
open OMA.S_mo_366707 Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev V2 := Fin 2 → ℂ

lemma hsI : star Complex.I = -Complex.I := Complex.conj_I
lemma hs2 : star (2:ℂ)⁻¹ = (2:ℂ)⁻¹ := by rw [star_inv₀, star_ofNat]
lemma hs2' : star (2:ℂ) = 2 := star_ofNat 2

lemma comm_of {G S : M2} (hu : Gᴴ * G = 1) (h : G * S * Gᴴ = S) : G * S = S * G := by
  calc G * S = G * S * (Gᴴ * G) := by rw [hu, Matrix.mul_one]
    _ = (G * S * Gᴴ) * G := by simp only [Matrix.mul_assoc]
    _ = S * G := by rw [h]

lemma comm_entries {G S : M2} (h : G * S = S * G) :
    G 0 0 * S 0 1 + G 0 1 * S 1 1 = S 0 0 * G 0 1 + S 0 1 * G 1 1 ∧
    G 1 0 * S 0 0 + G 1 1 * S 1 0 = S 1 0 * G 0 0 + S 1 1 * G 1 0 := by
  have := fun i j => congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
  exact ⟨this 0 1, this 1 0⟩

lemma scalar_of {G : M2} (hdet : G.det = 1) (hb : G 0 1 = 0) (hc : G 1 0 = 0)
    (had : G 0 0 = G 1 1) : G = 1 ∨ G = -1 := by
  rw [Matrix.det_fin_two, hb, hc, ← had] at hdet
  have h2 : (G 0 0 - 1) * (G 0 0 + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp h2 with h | h
  · left
    have h' : G 0 0 = 1 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, h', ← had]
  · right
    have h' : G 0 0 = -1 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, h', ← had]

lemma mink_herm (x : Fin 4 → ℝ) : (minkowskiMat x)ᴴ = minkowskiMat x := by
  ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat] <;> ring

lemma mink_det (x : Fin 4 → ℝ) : (minkowskiMat x).det =
    (x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [minkowskiMat]
  linear_combination ((x 2 : ℂ)) ^ 2 * Complex.I_sq

lemma eucl_det (x : Fin 4 → ℝ) : (euclidMat x).det =
    (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [euclidMat]
  linear_combination (-(x 1 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2) * Complex.I_sq

lemma su2_rel {g : M2} (h : IsSU2 g) :
    star (g 0 0) = g 1 1 ∧ star (g 1 0) = - g 0 1 ∧ star (g 0 1) = - g 1 0 ∧
      star (g 1 1) = g 0 0 := by
  have h1 : gᴴ = g.adjugate := by
    have := Matrix.inv_eq_left_inv h.1
    rw [← this, Matrix.inv_def, h.2]; simp
  have e := fun i j => congrFun (congrFun h1 i) j
  simp only [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] at e
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using e 0 0
  · simpa using e 0 1
  · simpa using e 1 0
  · simpa using e 1 1

lemma su2_rel' {g : M2} (h : IsSU2 g) :
    (starRingEnd ℂ) (g 0 0) = g 1 1 ∧ (starRingEnd ℂ) (g 1 0) = - g 0 1 ∧
      (starRingEnd ℂ) (g 0 1) = - g 1 0 ∧ (starRingEnd ℂ) (g 1 1) = g 0 0 := su2_rel h

/-- the quaternionic structure -/
def J0 (u : V2) : V2 := ![-star (u 1), star (u 0)]
def K' (u : V2) : V2 := ![star (u 1), -star (u 0)]

lemma J0_anti : IsAntilinear2 J0 := by
  constructor
  · intro u v; funext i; fin_cases i <;> simp [J0, star_add] <;> ring
  · intro c u; funext i; fin_cases i <;> simp [J0, star_mul']

lemma J0_comm {g : M2} (h : IsSU2 g) (u : V2) : J0 (g *ᵥ u) = g *ᵥ J0 u := by
  obtain ⟨r1, r2, r3, r4⟩ := su2_rel' h
  funext i; fin_cases i
  · simp only [J0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [star_add, star_mul']
    linear_combination (-(starRingEnd ℂ) (u 0)) * r2 + (-(starRingEnd ℂ) (u 1)) * r4
  · simp only [J0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [star_add, star_mul']
    linear_combination ((starRingEnd ℂ) (u 0)) * r1 + ((starRingEnd ℂ) (u 1)) * r3

lemma J0_sq (u : V2) : J0 (J0 u) = -u := by
  funext i; fin_cases i <;> simp [J0]

lemma K'J0 (u : V2) : K' (J0 u) = u := by
  funext i; fin_cases i <;> simp [J0, K']

lemma J0K' (u : V2) : J0 (K' u) = u := by
  funext i; fin_cases i <;> simp [J0, K']

def gD : M2 := !![Complex.I, 0; 0, -Complex.I]
def gW : M2 := !![0, 1; -1, 0]
def e0 : V2 := ![1, 0]
def e1 : V2 := ![0, 1]

lemma gD_su2 : IsSU2 gD := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · simp [gD, Matrix.det_fin_two]

lemma gW_su2 : IsSU2 gW := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gW, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · simp [gW, Matrix.det_fin_two]

lemma gD_sl : IsSL2C gD := gD_su2.2

lemma no_real (C : V2 → V2) (hsm : ∀ (c : ℂ) u, C (c • u) = star c • C u)
    (hD : ∀ u, C (gD *ᵥ u) = gD *ᵥ C u) (hW : ∀ u, C (gW *ᵥ u) = gW *ᵥ C u) :
    C (C e0) ≠ e0 := by
  intro hC
  have m0 : gD *ᵥ e0 = Complex.I • e0 := by
    funext i; fin_cases i <;> simp [gD, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have m1 : gD *ᵥ e1 = (-Complex.I) • e1 := by
    funext i; fin_cases i <;> simp [gD, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have mW : gW *ᵥ e1 = e0 := by
    funext i; fin_cases i <;> simp [gW, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have k0 := hD e0
  rw [m0, hsm, hsI] at k0
  have k00 := congrFun k0 0
  simp only [gD, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at k00
  simp at k00
  have a0 : C e0 0 = 0 := by
    first
    | exact k00
    | linear_combination (Complex.I / 2) * k00 + (C e0 0) * Complex.I_sq
    | linear_combination (-Complex.I / 2) * k00 + (C e0 0) * Complex.I_sq
  have k1 := hD e1
  rw [m1, hsm, star_neg, hsI, neg_neg] at k1
  have k11 := congrFun k1 1
  simp only [gD, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at k11
  simp at k11
  have a1 : C e1 1 = 0 := by
    first
    | exact k11
    | linear_combination (Complex.I / 2) * k11 + (C e1 1) * Complex.I_sq
    | linear_combination (-Complex.I / 2) * k11 + (C e1 1) * Complex.I_sq
  have kW := hW e1
  rw [mW] at kW
  have kW1 := congrFun kW 1
  simp [gW, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at kW1
  -- kW1 : C e0 1 = - C e1 0
  have hv : C e0 = (C e0 1) • e1 := by
    funext i; fin_cases i <;> simp [e1, a0]
  rw [hv, hsm, kW1] at hC
  have hc0 := congrFun hC 0
  simp only [Pi.smul_apply, smul_eq_mul] at hc0
  rw [show e0 0 = 1 from rfl, star_neg] at hc0
  have hn : star (C e1 0) * C e1 0 = ((Complex.normSq (C e1 0) : ℝ) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (C e1 0)
  have h3 : ((Complex.normSq (C e1 0) : ℝ) : ℂ) = -1 := by
    rw [← hn]
    first | linear_combination -hc0 | linear_combination hc0
  have h4 := congrArg Complex.re h3
  simp at h4
  linarith [Complex.normSq_nonneg (C e1 0)]

lemma vanish (C : V2 → V2) (hadd : ∀ u v, C (u + v) = C u + C v)
    (hsm : ∀ (c : ℂ) u, C (c • u) = star c • C u) (a b : ℂ) (hab : a ≠ b)
    (ha : star a = a) (hb : star b = b)
    (hP : ∀ u, C (!![a, 0; 0, b] *ᵥ u) = !![a, 0; 0, b] *ᵥ C u)
    (hD : ∀ u, C (gD *ᵥ u) = gD *ᵥ C u) : ∀ u, C u = 0 := by
  have m0 : gD *ᵥ e0 = Complex.I • e0 := by
    funext i; fin_cases i <;> simp [gD, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have m1 : gD *ᵥ e1 = (-Complex.I) • e1 := by
    funext i; fin_cases i <;> simp [gD, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have p0 : !![a, 0; 0, b] *ᵥ e0 = a • e0 := by
    funext i; fin_cases i <;> simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have p1 : !![a, 0; 0, b] *ᵥ e1 = b • e1 := by
    funext i; fin_cases i <;> simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have c0 : C e0 = 0 := by
    have k := hP e0
    rw [p0, hsm, ha] at k
    have k1 := congrFun k 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at k1
    have kd := hD e0
    rw [m0, hsm, hsI] at kd
    have kd0 := congrFun kd 0
    simp [gD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at kd0
    funext i; fin_cases i
    · simp
      first
      | exact kd0
      | linear_combination (Complex.I / 2) * kd0 + (C e0 0) * Complex.I_sq
      | linear_combination (-Complex.I / 2) * kd0 + (C e0 0) * Complex.I_sq
    · simp
      first
      | exact k1
      | exact (k1.resolve_left hab)
      | exact (k1.resolve_left (Ne.symm hab))
      | (have : (a - b) * C e0 1 = 0 := by linear_combination k1
         exact (mul_eq_zero.mp this).resolve_left hab')
  have c1 : C e1 = 0 := by
    have k := hP e1
    rw [p1, hsm, hb] at k
    have k0 := congrFun k 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at k0
    have kd := hD e1
    rw [m1, hsm, star_neg, hsI, neg_neg] at kd
    have kd1 := congrFun kd 1
    simp [gD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at kd1
    funext i; fin_cases i
    · simp
      first
      | exact k0
      | exact (k0.resolve_left hab)
      | exact (k0.resolve_left (Ne.symm hab))
      | (have : (a - b) * C e1 0 = 0 := by linear_combination -k0
         exact (mul_eq_zero.mp this).resolve_left hab')
    · simp
      first
      | exact kd1
      | linear_combination (Complex.I / 2) * kd1 + (C e1 1) * Complex.I_sq
      | linear_combination (-Complex.I / 2) * kd1 + (C e1 1) * Complex.I_sq
  intro u
  have hu : u = u 0 • e0 + u 1 • e1 := by
    funext i; fin_cases i <;> simp [e0, e1]
  rw [hu, hadd, hsm, hsm, c0, c1]; simp

noncomputable def gA : M2 := !![2, 0; 0, (2:ℂ)⁻¹]

lemma gA_sl : IsSL2C gA := by
  simp [IsSL2C, gA, Matrix.det_fin_two]

lemma invCT_gA : invConjTranspose gA = !![(2:ℂ)⁻¹, 0; 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invConjTranspose, gA, hs2, hs2']

lemma invCT_gD : invConjTranspose gD = gD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invConjTranspose, gD, hsI]

lemma two_ne : (2:ℂ) ≠ (2:ℂ)⁻¹ := by norm_num

/-- Dirac real structure for Spin(1,3). -/
def CD (ψ : V2 × V2) : V2 × V2 := (K' ψ.2, J0 ψ.1)

lemma J0_lor (g : M2) (u : V2) : J0 (g *ᵥ u) = invConjTranspose g *ᵥ J0 u := by
  funext i; fin_cases i <;>
    simp [J0, invConjTranspose, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add,
      star_mul'] <;> ring

lemma K'_lor (g : M2) (v : V2) : K' (invConjTranspose g *ᵥ v) = g *ᵥ K' v := by
  funext i; fin_cases i <;>
    simp [K', invConjTranspose, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add,
      star_mul'] <;> ring

def uOf (x : Fin 4 → ℝ) : V2 :=
  ![(x 0 : ℂ) + Complex.I * (x 1 : ℂ), (x 2 : ℂ) + Complex.I * (x 3 : ℂ)]

lemma CD_fix (u : V2) : CD (u, J0 u) = (u, J0 u) := by
  simp [CD, K'J0]

def Φ (x : Fin 4 → ℝ) : {ψ : V2 × V2 // CD ψ = ψ} := ⟨(uOf x, J0 (uOf x)), CD_fix _⟩

lemma part1a : (∀ g, IsSL2C g → ∀ x : Fin 4 → ℝ,
        (g * minkowskiMat x * g.conjTranspose).det =
          ((x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2) ∧
        (g * minkowskiMat x * g.conjTranspose).conjTranspose =
          g * minkowskiMat x * g.conjTranspose) ∧
      (∀ g, IsSL2C g →
        ((∀ x : Fin 4 → ℝ, g * minkowskiMat x * g.conjTranspose = minkowskiMat x) ↔
          g = 1 ∨ g = -1)) := by
  refine ⟨fun g hg x => ⟨?_, ?_⟩, fun g hg => ⟨fun hall => ?_, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hg, mink_det]; simp
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mink_herm, Matrix.mul_assoc]
  · have M0 : minkowskiMat ![1, 0, 0, 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMat]
    have h0 := hall ![1, 0, 0, 0]
    rw [M0, Matrix.mul_one] at h0
    have hu : gᴴ * g = 1 := mul_eq_one_comm.mp h0
    have c3 := comm_entries (comm_of hu (hall ![0, 0, 0, 1]))
    have c1 := comm_entries (comm_of hu (hall ![0, 1, 0, 0]))
    have s00 : minkowskiMat ![0, 0, 0, 1] 0 0 = 1 := by simp [minkowskiMat]
    have s01 : minkowskiMat ![0, 0, 0, 1] 0 1 = 0 := by simp [minkowskiMat]
    have s10 : minkowskiMat ![0, 0, 0, 1] 1 0 = 0 := by simp [minkowskiMat]
    have s11 : minkowskiMat ![0, 0, 0, 1] 1 1 = -1 := by simp [minkowskiMat]
    have t00 : minkowskiMat ![0, 1, 0, 0] 0 0 = 0 := by simp [minkowskiMat]
    have t01 : minkowskiMat ![0, 1, 0, 0] 0 1 = 1 := by simp [minkowskiMat]
    have t10 : minkowskiMat ![0, 1, 0, 0] 1 0 = 1 := by simp [minkowskiMat]
    have t11 : minkowskiMat ![0, 1, 0, 0] 1 1 = 0 := by simp [minkowskiMat]
    rw [s00, s01, s10, s11] at c3
    rw [t00, t01, t10, t11] at c1
    exact scalar_of hg (by linear_combination (-1/2 : ℂ) * c3.1)
      (by linear_combination (1/2 : ℂ) * c3.2) (by linear_combination c1.1)
  · rintro (rfl | rfl) x <;> simp

lemma part1b : (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ → ∀ x : Fin 4 → ℝ,
        (g₁ * euclidMat x * g₂.conjTranspose).det =
          ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2)) ∧
      (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
        ((∀ x : Fin 4 → ℝ, g₁ * euclidMat x * g₂.conjTranspose = euclidMat x) ↔
          (g₁ = 1 ∧ g₂ = 1) ∨ (g₁ = -1 ∧ g₂ = -1))) := by
  refine ⟨fun g₁ g₂ h₁ h₂ x => ?_, fun g₁ g₂ h₁ h₂ => ⟨fun hall => ?_, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, h₁.2, h₂.2, eucl_det]; simp
  · have E0 : euclidMat ![1, 0, 0, 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [euclidMat]
    have h0 := hall ![1, 0, 0, 0]
    rw [E0, Matrix.mul_one] at h0
    have heq : g₁ = g₂ := by
      calc g₁ = g₁ * (g₂ᴴ * g₂) := by rw [h₂.1, Matrix.mul_one]
        _ = g₂ := by rw [← Matrix.mul_assoc, h0, Matrix.one_mul]
    subst heq
    have hu := h₁.1
    have c3 := comm_entries (comm_of hu (hall ![0, 0, 0, 1]))
    have c2 := comm_entries (comm_of hu (hall ![0, 0, 1, 0]))
    have s00 : euclidMat ![0, 0, 0, 1] 0 0 = Complex.I := by simp [euclidMat]
    have s01 : euclidMat ![0, 0, 0, 1] 0 1 = 0 := by simp [euclidMat]
    have s10 : euclidMat ![0, 0, 0, 1] 1 0 = 0 := by simp [euclidMat]
    have s11 : euclidMat ![0, 0, 0, 1] 1 1 = -Complex.I := by simp [euclidMat]
    have t00 : euclidMat ![0, 0, 1, 0] 0 0 = 0 := by simp [euclidMat]
    have t01 : euclidMat ![0, 0, 1, 0] 0 1 = 1 := by simp [euclidMat]
    have t10 : euclidMat ![0, 0, 1, 0] 1 0 = -1 := by simp [euclidMat]
    have t11 : euclidMat ![0, 0, 1, 0] 1 1 = 0 := by simp [euclidMat]
    rw [s00, s01, s10, s11] at c3
    rw [t00, t01, t10, t11] at c2
    rcases scalar_of h₁.2
      (by linear_combination (Complex.I / 2) * c3.1 + (g₁ 0 1) * Complex.I_sq)
      (by linear_combination (-Complex.I / 2) * c3.2 + (g₁ 1 0) * Complex.I_sq)
      (by linear_combination c2.1) with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp

lemma part2a : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
    IsSl2C A ↔ ∃! p : {X // IsSu2 X} × {Y // IsSu2 Y}, A = p.1.1 + Complex.I • p.2.1 := by
  intro A
  constructor
  · intro hA
    have hA' : A 0 0 + A 1 1 = 0 := hA
    have hs : star (A 0 0) + star (A 1 1) = 0 := by rw [← star_add, hA', star_zero]
    refine ⟨(⟨(2:ℂ)⁻¹ • (A - Aᴴ), ?_, ?_⟩, ⟨(-(Complex.I * (2:ℂ)⁻¹)) • (A + Aᴴ), ?_, ?_⟩), ?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_star, hs2]
      ring
    · simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (2:ℂ)⁻¹ * hA' - (2:ℂ)⁻¹ * hs
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, smul_eq_mul, star_mul', star_add, star_neg, star_star, hs2, hsI]
      ring
    · simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      linear_combination (-(Complex.I * (2:ℂ)⁻¹)) * hA' + (-(Complex.I * (2:ℂ)⁻¹)) * hs
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, smul_eq_mul]
      linear_combination ((2:ℂ)⁻¹ * (A i j + star (A j i))) * Complex.I_sq
    · rintro ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ hEq
      have hEq' : A = X + Complex.I • Y := hEq
      have ent : ∀ i j, A i j = X i j + Complex.I * Y i j := by
        intro i j; rw [hEq']; simp
      have hXa : ∀ i j, star (X j i) = - X i j := by
        intro i j; have := congrFun (congrFun hX.1 i) j; simpa [Matrix.conjTranspose_apply] using this
      have hYa : ∀ i j, star (Y j i) = - Y i j := by
        intro i j; have := congrFun (congrFun hY.1 i) j; simpa [Matrix.conjTranspose_apply] using this
      have ent2 : ∀ i j, star (A j i) = - X i j + Complex.I * Y i j := by
        intro i j
        rw [ent j i, star_add, star_mul', hXa, hYa, hsI]; ring
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        linear_combination (-(2:ℂ)⁻¹) * ent i j + (2:ℂ)⁻¹ * ent2 i j
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        linear_combination ((Complex.I * (2:ℂ)⁻¹)) * ent i j +
          ((Complex.I * (2:ℂ)⁻¹)) * ent2 i j + (Y i j) * Complex.I_sq
  · rintro ⟨⟨⟨X, hX⟩, ⟨Y, hY⟩⟩, hp, -⟩
    have hp' : A = X + Complex.I • Y := hp
    show A 0 0 + A 1 1 = 0
    rw [hp']
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hX.2 + Complex.I * hY.2

lemma part2b : (∀ g, IsSL2C g →
        g.conjTranspose * invConjTranspose g = 1 ∧ invConjTranspose g * g.conjTranspose = 1) := by
  intro g hg
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hg
  have hs : star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) = 1 := by
    rw [← star_mul', ← star_mul', ← star_sub, hd, star_one]
  have hs' : (starRingEnd ℂ) (g 0 0) * (starRingEnd ℂ) (g 1 1) -
      (starRingEnd ℂ) (g 0 1) * (starRingEnd ℂ) (g 1 0) = 1 := hs
  have h1 : g.conjTranspose * invConjTranspose g = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [invConjTranspose, Matrix.conjTranspose_apply] <;>
      first | linear_combination hs' | ring
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma part2c : ∀ g, IsSU2 g → invConjTranspose g = g := by
  intro g h
  obtain ⟨r1, r2, r3, r4⟩ := su2_rel h
  obtain ⟨q1, q2, q3, q4⟩ := su2_rel' h
  ext i j; fin_cases i <;> fin_cases j <;> simp [invConjTranspose, r1, r2, r3, r4, q1, q2, q3, q4]

lemma part2d : ¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
        T.det ≠ 0 ∧ ∀ g, IsSL2C g → T * g = invConjTranspose g * T := by
  rintro ⟨T, hT, h⟩
  have kA := h gA gA_sl
  rw [invCT_gA] at kA
  have kD := h gD gD_sl
  rw [invCT_gD] at kD
  have a := fun i j => congrFun (congrFun kA i) j
  have d := fun i j => congrFun (congrFun kD i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a d
  have a00 := a 0 0
  have a11 := a 1 1
  have d01 := d 0 1
  have d10 := d 1 0
  simp [gA, gD] at a00 a11 d01 d10
  have z00 : T 0 0 = 0 := by
    first | exact a00 | linear_combination (2/3 : ℂ) * a00 | linear_combination (-2/3 : ℂ) * a00
  have z11 : T 1 1 = 0 := by
    first | exact a11 | linear_combination (2/3 : ℂ) * a11 | linear_combination (-2/3 : ℂ) * a11
  have z01 : T 0 1 = 0 := by
    first
    | exact d01
    | linear_combination (Complex.I / 2) * d01 + (T 0 1) * Complex.I_sq
    | linear_combination (-Complex.I / 2) * d01 + (T 0 1) * Complex.I_sq
  apply hT
  rw [Matrix.det_fin_two, z00, z11, z01]; ring

lemma part3 : (∃ J, IsAntilinear2 J ∧
        (∀ g, IsSU2 g → ∀ u, J (Matrix.mulVec g u) = Matrix.mulVec g (J u)) ∧
        ∀ u, J (J u) = -u) ∧
      (¬ ∃ C, IsAntilinear2 C ∧
        (∀ g, IsSU2 g → ∀ u, C (Matrix.mulVec g u) = Matrix.mulVec g (C u)) ∧
        ∀ u, C (C u) = u) ∧
      (¬ ∃ C, IsAntilinearDirac C ∧
        (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
          ∀ ψ, C (spin4DiracAct g₁ g₂ ψ) = spin4DiracAct g₁ g₂ (C ψ)) ∧
        ∀ ψ, C (C ψ) = ψ) ∧
      (∃ J, IsAntilinearDirac J ∧
        (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
          ∀ ψ, J (spin4DiracAct g₁ g₂ ψ) = spin4DiracAct g₁ g₂ (J ψ)) ∧
        ∀ ψ, J (J ψ) = -ψ) := by
  have one_su2 : IsSU2 (1 : M2) := ⟨by simp, by simp⟩
  refine ⟨⟨J0, J0_anti, fun g hg u => J0_comm hg u, J0_sq⟩, ?_, ?_, ?_⟩
  · rintro ⟨C, hC, hcomm, hsq⟩
    exact no_real C hC.2 (hcomm gD gD_su2) (hcomm gW gW_su2) (hsq e0)
  · rintro ⟨C, hC, hcomm, hsq⟩
    let C1 : V2 → V2 := fun u => (C (u, 0)).1
    have hsm : ∀ (c : ℂ) u, C1 (c • u) = star c • C1 u := by
      intro c u
      have : ((c • u, (0 : V2)) : V2 × V2) = c • (u, 0) := by simp
      simp only [C1]; rw [this, hC.2]; rfl
    have hcm : ∀ g, IsSU2 g → ∀ u, C1 (g *ᵥ u) = g *ᵥ C1 u := by
      intro g hg u
      have := hcomm g 1 hg one_su2 (u, 0)
      simp only [spin4DiracAct, Matrix.mulVec_zero] at this
      simp only [C1]; rw [this]
    have hsnd : (C (e0, 0)).2 = 0 := by
      have := hcomm 1 gD one_su2 gD_su2 (e0, 0)
      simp only [spin4DiracAct, Matrix.mulVec_zero, Matrix.one_mulVec] at this
      have k := congrArg Prod.snd this
      simp only at k
      funext i
      have ki := congrFun k i
      fin_cases i
      · simp [gD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at ki ⊢
        first | exact ki | (have h' : (1 - Complex.I) * (C (e0, 0)).2 0 = 0 := by linear_combination ki
                            exact (mul_eq_zero.mp h').resolve_left (by
                              intro h0; have := congrArg Complex.re h0; simp at this))
      · simp [gD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at ki ⊢
        first | exact ki | (have h' : (1 + Complex.I) * (C (e0, 0)).2 1 = 0 := by linear_combination ki
                            exact (mul_eq_zero.mp h').resolve_left (by
                              intro h0; have := congrArg Complex.re h0; simp at this))
    apply no_real C1 hsm (hcm gD gD_su2) (hcm gW gW_su2)
    have hpair : C (e0, 0) = (C1 e0, 0) := Prod.ext rfl hsnd
    have := hsq (e0, 0)
    rw [hpair] at this
    simp only [C1]
    rw [this]
  · refine ⟨fun ψ => (J0 ψ.1, J0 ψ.2), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y; simp only [Prod.fst_add, Prod.snd_add, J0_anti.1]; rfl
    · intro c x; simp only [Prod.smul_fst, Prod.smul_snd, J0_anti.2]; rfl
    · intro g₁ g₂ h₁ h₂ ψ; simp only [spin4DiracAct, J0_comm h₁, J0_comm h₂]
    · intro ψ; simp only [J0_sq]; rfl

lemma part4 : (∀ C, IsAntilinear2 C →
        (∀ g, IsSL2C g → ∀ u, C (spin13LeftAct g u) = spin13LeftAct g (C u)) →
        ∀ u, C u = 0) ∧
      (∀ C, IsAntilinear2 C →
        (∀ g, IsSL2C g → ∀ v, C (spin13RightAct g v) = spin13RightAct g (C v)) →
        ∀ v, C v = 0) ∧
      (∃ C, IsAntilinearDirac C ∧
        (∀ g, IsSL2C g → ∀ ψ, C (spin13DiracAct g ψ) = spin13DiracAct g (C ψ)) ∧
        (∀ ψ, C (C ψ) = ψ) ∧
        ∃ Φ : (Fin 4 → ℝ) → {ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ) // C ψ = ψ},
          Function.Bijective Φ ∧
          (∀ x y, (Φ (x + y)).1 = (Φ x).1 + (Φ y).1) ∧
          (∀ r : ℝ, ∀ x, (Φ (r • x)).1 = (r : ℂ) • (Φ x).1)) := by
  refine ⟨fun C hC h => ?_, fun C hC h => ?_, ?_⟩
  · exact vanish C hC.1 hC.2 2 (2:ℂ)⁻¹ two_ne hs2' hs2 (h gA gA_sl) (h gD gD_sl)
  · have hA := h gA gA_sl
    have hD := h gD gD_sl
    simp only [spin13RightAct, invCT_gA, invCT_gD] at hA hD
    exact vanish C hC.1 hC.2 (2:ℂ)⁻¹ 2 (Ne.symm two_ne) hs2 hs2' hA hD
  · refine ⟨CD, ⟨?_, ?_⟩, ?_, ?_, Φ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [CD, J0, K', star_add] <;> ring
    · intro c x
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [CD, J0, K', star_mul']
    · intro g hg ψ
      simp only [CD, spin13DiracAct, spin13LeftAct, spin13RightAct, J0_lor, K'_lor]
    · intro ψ; simp [CD, K'J0, J0K']
    · intro x y hxy
      have h1 := congrArg (fun p => p.1.1) hxy
      simp only [Φ] at h1
      have a0 := congrFun h1 0
      have a1 := congrFun h1 1
      simp [uOf, Complex.ext_iff] at a0 a1
      funext i; fin_cases i
      · exact a0.1
      · exact a0.2
      · exact a1.1
      · exact a1.2
    · rintro ⟨ψ, hψ⟩
      refine ⟨![(ψ.1 0).re, (ψ.1 0).im, (ψ.1 1).re, (ψ.1 1).im], ?_⟩
      have hu : uOf ![(ψ.1 0).re, (ψ.1 0).im, (ψ.1 1).re, (ψ.1 1).im] = ψ.1 := by
        funext i; fin_cases i <;> simp [uOf] <;> rw [mul_comm] <;> exact Complex.re_add_im _
      have h2 : J0 ψ.1 = ψ.2 := congrArg Prod.snd hψ
      apply Subtype.ext
      simp only [Φ, hu, h2]
    · intro x y
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [Φ, uOf, J0, star_add] <;> ring
    · intro r x
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [Φ, uOf, J0, star_add, star_mul', Complex.conj_ofReal] <;> ring

end OMA.Sol366707

open OMA.Sol366707 in
/-- All parts by explicit 2×2 complex matrix computations: commuting with Pauli/quaternion units
forces ±1, explicit (anti-)Hermitian splitting, and explicit (anti)linear structures J(u)=(-ū₁,ū₀). -/
theorem OMA.solution : type_of% @OMA.S_mo_366707.main :=
  ⟨⟨part1a.1, part1a.2⟩, ⟨part1b.1, part1b.2⟩, ⟨part2a, part2b, part2c, part2d⟩, part3, part4⟩
