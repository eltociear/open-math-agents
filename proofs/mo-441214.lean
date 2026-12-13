import OMAStatements.S_mo_441214
import Mathlib.Tactic

namespace OMA.P_mo_441214

open OMA.S_mo_441214

variable {m n : ℕ}

/-- The bilinear form `uᵀ A v`. -/
def B (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * u i * v j

theorem mv (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin m) :
    A.mulVec v i = ∑ j, A i j * v j := by
  simp [Matrix.mulVec, dotProduct]

theorem mvT (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (j : Fin n) :
    A.transpose.mulVec u j = ∑ i, A i j * u i := by
  simp [Matrix.mulVec, dotProduct]

theorem expand (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) = frobSq A - 2 * B A u v + sqNorm u * sqNorm v := by
  unfold frobSq B sqNorm rankOne
  rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.of_apply]
  ring

theorem B1 (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    B A u v = ∑ j, v j * A.transpose.mulVec u j := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mvT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem B2 (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    B A u v = ∑ i, u i * A.mulVec v i := by
  unfold B
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sqNorm_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem sqNorm_eq_zero {k : ℕ} (x : Fin k → ℝ) (h : sqNorm x = 0) : x = 0 := by
  funext i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h i
    (Finset.mem_univ i)
  simpa using h1

theorem t1 (v w : Fin n → ℝ) (U : ℝ) (hU : U ≠ 0) :
    -2 * (∑ j, v j * w j) + U * sqNorm v =
      -2 * (∑ j, w j / U * w j) + U * sqNorm (fun j => w j / U) +
        U * sqNorm (v - fun j => w j / U) := by
  unfold sqNorm
  simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp <;> ring

theorem t1b (w : Fin n → ℝ) (U : ℝ) (hU : U ≠ 0) :
    -2 * (∑ j, w j / U * w j) + U * sqNorm (fun j => w j / U) = -(1 / U) * sqNorm w := by
  unfold sqNorm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp <;> ring

theorem sc1 (a V : ℝ) (hV : V ≠ 0) : 2 * V * (max a 0 / V) - 2 * max (-a) 0 = 2 * a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -a ≤ 0)]
    field_simp <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -a)]
    simp only [zero_div]
    ring

theorem sc2 (a V : ℝ) (hV : 0 < V) : 0 ≤ max a 0 / V :=
  div_nonneg (le_max_right _ _) hV.le

theorem sc3 (a : ℝ) : 0 ≤ 2 * max (-a) 0 :=
  mul_nonneg (by norm_num) (le_max_right _ _)

theorem sc4 (a V : ℝ) : 2 * max (-a) 0 * (max a 0 / V) = 0 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right (by linarith : -a ≤ 0)]
    ring
  · rw [max_eq_right h]
    simp

theorem sc5 (a u V : ℝ) (hV : V ≠ 0) :
    -2 * (u * a) + u ^ 2 * V =
      -2 * (max a 0 / V * a) + (max a 0 / V) ^ 2 * V + V * (u - max a 0 / V) ^ 2 +
        2 * max (-a) 0 * u := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -a ≤ 0)]
    field_simp <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -a)]
    simp only [zero_div]
    ring

theorem sc6 (a u μ V : ℝ) (hV : 0 < V) (h1 : 2 * V * u - μ = 2 * a) (hu : 0 ≤ u) (hμ : 0 ≤ μ)
    (h0 : μ * u = 0) : u = max a 0 / V ∧ μ = 2 * max (-a) 0 := by
  rcases mul_eq_zero.mp h0 with hm | hu0
  · have ha : a = V * u := by linarith
    have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hV.le hu
    rw [max_eq_left ha0, max_eq_right (by linarith : -a ≤ 0)]
    refine ⟨?_, by linarith⟩
    exact eq_div_of_mul_eq hV.ne' (by rw [ha]; ring)
  · have ha : a ≤ 0 := by rw [hu0] at h1; linarith
    rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a)]
    refine ⟨by rw [hu0]; simp, ?_⟩
    rw [hu0] at h1
    linarith

theorem t2 (a u : Fin m → ℝ) (V : ℝ) (hV : V ≠ 0) :
    -2 * (∑ i, u i * a i) + sqNorm u * V =
      -2 * (∑ i, max (a i) 0 / V * a i) + sqNorm (fun i => max (a i) 0 / V) * V +
        V * sqNorm (u - fun i => max (a i) 0 / V) + ∑ i, 2 * max (-(a i)) 0 * u i := by
  unfold sqNorm
  simp only [Pi.sub_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination sc5 (a i) (u i) V hV

theorem p1 (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hU : sqNorm u ≠ 0) :
    frobSq (A - rankOne u v) =
        frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) ∧
      frobSq (A - rankOne u (optV A u)) =
        frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u ∧
      frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) ∧
      (frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) ↔ v = optV A u) := by
  have e : optV A u = fun j => A.transpose.mulVec u j / sqNorm u := rfl
  have ha : frobSq (A - rankOne u v) =
      frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) := by
    rw [expand, expand, B1, B1]
    simp only [e]
    linear_combination t1 v (A.transpose.mulVec u) (sqNorm u) hU
  have hb : frobSq (A - rankOne u (optV A u)) =
      frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u := by
    rw [expand, B1]
    simp only [e]
    linear_combination t1b (A.transpose.mulVec u) (sqNorm u) hU
  have hpos : 0 < sqNorm u := lt_of_le_of_ne (sqNorm_nonneg u) (Ne.symm hU)
  have hnn : 0 ≤ sqNorm u * sqNorm (v - optV A u) := mul_nonneg hpos.le (sqNorm_nonneg _)
  refine ⟨ha, hb, by linarith, ?_⟩
  constructor
  · intro h
    have h0 : sqNorm u * sqNorm (v - optV A u) = 0 := by linarith
    have h1 : sqNorm (v - optV A u) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hU
      · exact h
    exact sub_eq_zero.mp (sqNorm_eq_zero _ h1)
  · intro h
    rw [← h]

theorem p2 (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (hV : sqNorm v ≠ 0) :
    (∀ i : Fin m, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i) ∧
      (∀ i : Fin m, 0 ≤ optU A v i) ∧
      (∀ i : Fin m, 0 ≤ optMu A v i) ∧
      (∑ i : Fin m, optMu A v i * optU A v i = 0) ∧
      (∀ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) →
        frobSq (A - rankOne u v) =
          frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
            ∑ i : Fin m, optMu A v i * u i ∧
        frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v)) ∧
      (∀ u μ : Fin m → ℝ,
        (∀ i : Fin m, 2 * sqNorm v * u i - μ i = 2 * A.mulVec v i) →
        (∀ i : Fin m, 0 ≤ u i) →
        (∀ i : Fin m, 0 ≤ μ i) →
        (∑ i : Fin m, μ i * u i = 0) →
        u = optU A v ∧ μ = optMu A v) := by
  have hpos : 0 < sqNorm v := lt_of_le_of_ne (sqNorm_nonneg v) (Ne.symm hV)
  have eU : optU A v = fun i => max (A.mulVec v i) 0 / sqNorm v := rfl
  have eM : optMu A v = fun i => 2 * max (-(A.mulVec v i)) 0 := rfl
  have key : ∀ u : Fin m → ℝ, frobSq (A - rankOne u v) =
      frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
        ∑ i : Fin m, optMu A v i * u i := by
    intro u
    rw [expand, expand, B2, B2]
    simp only [eU, eM]
    linear_combination t2 (A.mulVec v) u (sqNorm v) hV
  refine ⟨fun i => sc1 _ _ hV, fun i => sc2 _ _ hpos, fun i => sc3 _, ?_, ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ => sc4 _ _
  · intro u hu
    refine ⟨key u, ?_⟩
    rw [key u]
    have h1 : 0 ≤ sqNorm v * sqNorm (u - optU A v) := mul_nonneg hpos.le (sqNorm_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin m, optMu A v i * u i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sc3 _) (hu i)
    linarith
  · intro u μ h1 hu hμ h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hμ i) (hu i))).mp h0
    have hall : ∀ i, u i = optU A v i ∧ μ i = optMu A v i := fun i =>
      sc6 _ _ _ _ hpos (h1 i) (hu i) (hμ i) (hz i (Finset.mem_univ i))
    exact ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩

theorem sq_smul {k : ℕ} (c : ℝ) (x : Fin k → ℝ) : sqNorm (c • x) = c ^ 2 * sqNorm x := by
  unfold sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem p3 (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ)
    (hc : 0 < c) :
    rankOne (c • u) (c⁻¹ • v) = rankOne u v ∧
      optV A (c • u) = c⁻¹ • optV A u ∧
      optU A (c • v) = c⁻¹ • optU A v ∧
      rankOne (optU A (c • v)) (c • v) = rankOne (optU A v) v := by
  have hc0 : c ≠ 0 := hc.ne'
  have h3 : optU A (c • v) = c⁻¹ • optU A v := by
    funext i
    simp only [optU, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.mulVec_smul, sq_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hm : max (c * A.mulVec v i) 0 = c * max (A.mulVec v i) 0 := by
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    rw [hm]
    by_cases h : sqNorm v = 0
    · simp [h]
    · field_simp
  refine ⟨?_, ?_, h3, ?_⟩
  · ext i j
    simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  · funext j
    simp only [optV, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.mulVec_smul, sq_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : sqNorm u = 0
    · simp [h]
    · field_simp
  · rw [h3]
    ext i j
    simp only [rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem p4' (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ) (t : ℝ) (ht : t ≠ 0) (hU : sqNorm u₀ ≠ 0) :
    rankOne (fun i => u₀ i * t) (optV (rankOne u₀ v₀) (fun i => u₀ i * t)) = rankOne u₀ v₀ := by
  have hd : sqNorm (fun i => u₀ i * t) = t ^ 2 * sqNorm u₀ := by
    show ∑ i, (u₀ i * t) ^ 2 = t ^ 2 * ∑ i, u₀ i ^ 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  ext i j
  have hn : (rankOne u₀ v₀).transpose.mulVec (fun i => u₀ i * t) j = v₀ j * t * sqNorm u₀ := by
    rw [mvT]
    unfold sqNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [rankOne, Matrix.of_apply]
    ring
  show u₀ i * t * ((rankOne u₀ v₀).transpose.mulVec (fun i => u₀ i * t) j /
    sqNorm (fun i => u₀ i * t)) = u₀ i * v₀ j
  rw [hn, hd]
  field_simp

theorem p4 (u₀ : Fin m → ℝ) (v₀ v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u₀ i) (hU : sqNorm u₀ ≠ 0)
    (hs : 0 < ∑ j, v₀ j * v j) :
    rankOne (optU (rankOne u₀ v₀) v) (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v)) =
        rankOne u₀ v₀ ∧
      frobSq (rankOne u₀ v₀ -
        rankOne (optU (rankOne u₀ v₀) v) (optV (rankOne u₀ v₀) (optU (rankOne u₀ v₀) v))) = 0 := by
  have hV : sqNorm v ≠ 0 := by
    intro h
    have h0 := sqNorm_eq_zero v h
    rw [h0] at hs
    simp at hs
  have hpos : 0 < sqNorm v := lt_of_le_of_ne (sqNorm_nonneg v) (Ne.symm hV)
  have h1 : ∀ i, (rankOne u₀ v₀).mulVec v i = u₀ i * ∑ j, v₀ j * v j := by
    intro i
    rw [mv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rankOne, Matrix.of_apply]
    ring
  have hu1 : optU (rankOne u₀ v₀) v = fun i => u₀ i * ((∑ j, v₀ j * v j) / sqNorm v) := by
    funext i
    show max ((rankOne u₀ v₀).mulVec v i) 0 / sqNorm v = _
    rw [h1, max_eq_left (mul_nonneg (hu i) hs.le)]
    ring
  have ht : (∑ j, v₀ j * v j) / sqNorm v ≠ 0 := (div_pos hs hpos).ne'
  have hmain := p4' u₀ v₀ _ ht hU
  rw [hu1]
  refine ⟨hmain, ?_⟩
  rw [hmain]
  simp [frobSq]

end OMA.P_mo_441214

/-- Expand the Frobenius error as a quadratic in u and v via the bilinear form uᵀAv, reducing every claim to termwise scalar identities in max(a,0) and max(-a,0). -/
theorem OMA.solution : type_of% @OMA.S_mo_441214.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m n A u v hU
    exact OMA.P_mo_441214.p1 A u v hU
  · intro m n A v hV
    exact OMA.P_mo_441214.p2 A v hV
  · intro m n A u v hu hV hU
    exact ⟨(OMA.P_mo_441214.p1 A (OMA.S_mo_441214.optU A v) v hU).2.2.1,
      ((OMA.P_mo_441214.p2 A v hV).2.2.2.2.1 u hu).2⟩
  · intro m n A u v c hc
    exact OMA.P_mo_441214.p3 A u v c hc
  · intro m n u₀ v₀ v hu hU hs
    exact OMA.P_mo_441214.p4 u₀ v₀ v hu hU hs
