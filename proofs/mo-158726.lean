import OMAStatements.S_mo_158726
import Mathlib

namespace OMA.S_mo_158726

theorem intDot_eq : ∀ {n : Nat} (u v : Fin n → Int), intDot u v = ∑ i, u i * v i
  | 0, _, _ => by simp [intDot]
  | n + 1, u, v => by
    rw [intDot, Fin.sum_univ_succ, intDot_eq]

theorem finSum_eq {K : Type} [Field K] : ∀ {n : Nat} (f : Fin n → K), finSum f = ∑ i, f i
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    rw [finSum, Fin.sum_univ_succ, finSum_eq]

theorem simplex_sq (n : Nat) :
    intMatMul (simplexVertexMat n) (simplexVertexMat n) = intMatId n := by
  funext i j
  simp only [intMatMul, intDot_eq, intMatId]
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [simplexVertexMat, Fin.succ_ne_zero, Finset.sum_ite_eq'] <;>
      exact fun h => Fin.succ_ne_zero _ h.symm

theorem int_one {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * y = 1) : x = 1 ∧ y = 1 :=
  ⟨Int.eq_one_of_mul_eq_one_right hx h, Int.eq_one_of_mul_eq_one_left hy h⟩

theorem not_two : ¬ ∃ g1 g2 : Int × Int, GeneratedByTwo g1 g2 := by
  rintro ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩, hgen⟩
  obtain ⟨a, b, h1, h2⟩ := hgen (1, 0) ⟨by norm_num, by norm_num⟩
  obtain ⟨c, d, h3, h4⟩ := hgen (0, 1) ⟨by norm_num, by norm_num⟩
  obtain ⟨e, f, h5, h6⟩ := hgen (2, -1) ⟨by norm_num, by norm_num⟩
  simp only at *
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have hc0 : (0 : ℤ) ≤ c := by positivity
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have he : (0 : ℤ) ≤ e := by positivity
  have hf : (0 : ℤ) ≤ f := by positivity
  have hc : (c : ℤ) * p1 = 0 := by nlinarith [mul_nonneg hc0 hp1, mul_nonneg hd0 hp2]
  have hd : (d : ℤ) * p2 = 0 := by nlinarith [mul_nonneg hc0 hp1, mul_nonneg hd0 hp2]
  rcases mul_eq_zero.1 hc with hc | hc <;> rcases mul_eq_zero.1 hd with hd | hd
  · rw [hc, hd] at h4; simp at h4
  · simp only [hc, hd, zero_mul, mul_zero, zero_add, add_zero] at h1 h2 h3 h4 h5 h6
    have h4' : (d : ℤ) * q2 = 1 := by linarith
    have h1' : (a : ℤ) * p1 = 1 := by linarith
    obtain ⟨hd1, hq21⟩ := int_one hd0 (by nlinarith) h4'
    obtain ⟨ha1, hp11⟩ := int_one ha hp1 h1'
    rw [hq21, ha1] at h2; rw [hp11] at hq1; rw [hq21] at h6
    have : q1 = 0 := by omega
    rw [this] at h6
    omega
  · simp only [hc, hd, zero_mul, mul_zero, zero_add, add_zero] at h1 h2 h3 h4 h5 h6
    have h4' : (c : ℤ) * q1 = 1 := by linarith
    have h1' : (b : ℤ) * p2 = 1 := by linarith
    obtain ⟨hc1, hq11⟩ := int_one hc0 (by nlinarith) h4'
    obtain ⟨hb1, hp21⟩ := int_one hb hp2 h1'
    rw [hq11, hb1] at h2; rw [hp21] at hq2; rw [hq11] at h6
    have : q2 = 0 := by omega
    rw [this] at h6
    omega
  · rw [hc, hd] at h1; simp at h1

end OMA.S_mo_158726

open OMA.S_mo_158726 in
/-- Explicit integer inverses, a parity/positivity case split for the A1 Hilbert basis, list induction for the Euler identity, and direct field algebra. -/
theorem OMA.solution : type_of% @OMA.S_mo_158726.main := by
  refine ⟨⟨fun n => ⟨_, simplex_sq n, simplex_sq n⟩, ?_, not_two⟩, ?_, ?_, ?_⟩
  · rintro ⟨B, hB, -⟩
    have h := congrFun (congrFun hB 1) 1
    simp [intMatMul, intDot, a1RayMat, intMatId] at h
    omega
  · intro K _ n
    refine ⟨?_, ?_⟩
    · intro f ℓ d z
      induction f with
      | nil => simp [faceRestrict, OMA.S_mo_158726.logDeriv, laurentEval, finSum_eq]
      | cons hd rest ih =>
        obtain ⟨c, m⟩ := hd
        simp only [faceRestrict]
        split_ifs with h
        · simp only [OMA.S_mo_158726.logDeriv, laurentEval]
          rw [finSum_eq] at ih ⊢
          have hdK : (d : K) = ∑ i, (ℓ i : K) * (m i : K) := by
            rw [← h, intDot_eq]; push_cast; rfl
          have hs : (∑ i, (ℓ i : K) * ((m i : K) * c * monomEval m z +
              laurentEval (OMA.S_mo_158726.logDeriv i (faceRestrict ℓ d rest)) z)) =
              (∑ i, (ℓ i : K) * (m i : K)) * (c * monomEval m z) +
              ∑ i, (ℓ i : K) * laurentEval (OMA.S_mo_158726.logDeriv i (faceRestrict ℓ d rest)) z := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hs, ih, ← hdK]
          ring
        · exact ih
    · intro I _ grad
      constructor
      · intro hT
        by_contra hne
        push_neg at hne
        have := (hT 1 (fun i => -grad i) (fun i hi => by simp [hne i hi])
          (fun j => by ring)).1
        exact one_ne_zero this
      · rintro ⟨j, hj, hg⟩ α β hβ hsum
        have hα : α = 0 := by
          have := hsum j
          rw [hβ j hj, add_zero] at this
          exact (mul_eq_zero.1 this).resolve_right hg
        refine ⟨hα, fun i => ?_⟩
        have := hsum i
        rw [hα, zero_mul, zero_add] at this
        exact this
  · intro K _ h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z1 z2 _ hz2 _; right; simp [tangentGrad, hz2]
    · simp [tangentF, tangentGrad]
    · intro z1 z2 _ hz2 _; right; simp [sncGrad, hz2]
    · intro z1 hz
      simp only [sncG, sncGrad] at *
      intro h0
      have : z1 = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h h2
        · exact h
      rw [this] at hz; norm_num at hz
    · intro z2 _; simp [sncGrad]
    · simp [sncG]
  · refine ⟨⟨fun i j => if i = j then 1 else if i.1 = 0 then -1 else 0, ?_, ?_⟩,
      ⟨fun i j => if i = j then (if i.1 = 0 then 2 else 1) else -1, ?_, ?_⟩, ?_⟩
    all_goals first
      | (intro m; simp [pullbackExceptionalIntersection]; ring)
      | (funext i j; fin_cases i <;> fin_cases j <;>
          simp [intMatMul, intDot, intMatId, a1Subcone1, a1Subcone2])
