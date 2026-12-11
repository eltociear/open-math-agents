import OMAStatements.S_mo_506523

namespace OMA.P506523
open OMA.S_mo_506523 NormedSpace

lemma b0 (x y z : Vec4) : a4Bracket x y z 0 =
    x 1 * (y 2 * z 3 - y 3 * z 2) - x 2 * (y 1 * z 3 - y 3 * z 1)
      + x 3 * (y 1 * z 2 - y 2 * z 1) := rfl
lemma b1 (x y z : Vec4) : a4Bracket x y z 1 =
    -(x 0 * (y 2 * z 3 - y 3 * z 2) - x 2 * (y 0 * z 3 - y 3 * z 0)
      + x 3 * (y 0 * z 2 - y 2 * z 0)) := rfl
lemma b2 (x y z : Vec4) : a4Bracket x y z 2 =
    x 0 * (y 1 * z 3 - y 3 * z 1) - x 1 * (y 0 * z 3 - y 3 * z 0)
      + x 3 * (y 0 * z 1 - y 1 * z 0) := rfl
lemma b3 (x y z : Vec4) : a4Bracket x y z 3 =
    -(x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0)
      + x 2 * (y 0 * z 1 - y 1 * z 0)) := rfl

lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k, P k := by
  intro k; fin_cases k <;> assumption

lemma vext {u v : Vec4} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) :
    u = v := funext (fin4_forall h0 h1 h2 h3)

lemma isTLB : IsTernaryLieBracket 4 a4Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    apply vext <;> simp only [b0, b1, b2, b3, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul] <;> ring

lemma skew (a b x y : Vec4) : dot4 (a4Bracket a b x) y = -dot4 x (a4Bracket a b y) := by
  simp only [dot4, b0, b1, b2, b3]; ring

lemma cubic (a b x : Vec4) :
    a4Bracket a b (a4Bracket a b (a4Bracket a b x)) =
      -(dot4 a a * dot4 b b - dot4 a b * dot4 a b) • a4Bracket a b x := by
  apply vext <;> simp only [dot4, b0, b1, b2, b3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma br_add (a b x y : Vec4) : a4Bracket a b (x + y) = a4Bracket a b x + a4Bracket a b y :=
  isTLB.2.2.2.2.1 a b x y
lemma br_smul (c : ℝ) (a b x : Vec4) : a4Bracket a b (c • x) = c • a4Bracket a b x :=
  isTLB.2.2.2.2.2.1 c a b x

def brL (a b : Vec4) : Vec4 →ₗ[ℝ] Vec4 where
  toFun := a4Bracket a b
  map_add' := br_add a b
  map_smul' c x := br_smul c a b x

noncomputable def Dl (a b : Vec4) : Vec4 →L[ℝ] Vec4 where
  toLinearMap := brL a b
  cont := by
    apply continuous_pi
    refine fin4_forall ?_ ?_ ?_ ?_
    · show Continuous (fun x : Vec4 => a4Bracket a b x 0); simp only [b0]; fun_prop
    · show Continuous (fun x : Vec4 => a4Bracket a b x 1); simp only [b1]; fun_prop
    · show Continuous (fun x : Vec4 => a4Bracket a b x 2); simp only [b2]; fun_prop
    · show Continuous (fun x : Vec4 => a4Bracket a b x 3); simp only [b3]; fun_prop

@[simp] lemma Dl_apply (a b x : Vec4) : Dl a b x = a4Bracket a b x := rfl

noncomputable instance instQAlg : NormedAlgebra ℚ (Vec4 →L[ℝ] Vec4) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

noncomputable def mu (a b x : Vec4) : Vec4 := exp (Dl a b) x

lemma Dl_smul_left (s : ℝ) (a b : Vec4) : Dl (s • a) b = s • Dl a b := by
  ext1 y; apply vext <;>
    simp only [Dl_apply, _root_.smul_apply, b0, b1, b2, b3, Pi.smul_apply,
      smul_eq_mul] <;> ring

lemma Dl_smul_right (s : ℝ) (a b : Vec4) : Dl a (s • b) = s • Dl a b := by
  ext1 y; apply vext <;>
    simp only [Dl_apply, _root_.smul_apply, b0, b1, b2, b3, Pi.smul_apply,
      smul_eq_mul] <;> ring

lemma Dl_swap (a b : Vec4) : Dl b a = -Dl a b := by
  ext1 y; apply vext <;>
    simp only [Dl_apply, _root_.neg_apply, b0, b1, b2, b3, Pi.neg_apply] <;> ring

lemma Dl_self (a : Vec4) : Dl a a = 0 := by
  ext1 y; apply vext <;>
    simp only [Dl_apply, _root_.zero_apply, b0, b1, b2, b3, Pi.zero_apply] <;> ring

lemma Dl_zero_left (b : Vec4) : Dl 0 b = 0 := by
  ext1 y; apply vext <;>
    simp only [Dl_apply, _root_.zero_apply, b0, b1, b2, b3, Pi.zero_apply] <;> ring

lemma Dl_zero_right (a : Vec4) : Dl a 0 = 0 := by
  ext1 y; apply vext <;>
    simp only [Dl_apply, _root_.zero_apply, b0, b1, b2, b3, Pi.zero_apply] <;> ring

lemma exp_neg_cancel (D : Vec4 →L[ℝ] Vec4) (x : Vec4) : exp (-D) (exp D x) = x := by
  have h : exp (-D + D) = exp (-D) * exp D := exp_add_of_commute (Commute.refl D).neg_left
  rw [neg_add_cancel, exp_zero] at h
  have := congrArg (fun F : Vec4 →L[ℝ] Vec4 => F x) h
  simpa using this.symm

lemma exp_cancel_neg (D : Vec4 →L[ℝ] Vec4) (x : Vec4) : exp D (exp (-D) x) = x := by
  simpa using exp_neg_cancel (-D) x

/-- derivative of the flow applied to a vector -/
lemma hasDerivAt_flow (D : Vec4 →L[ℝ] Vec4) (x : Vec4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • D) x) (D (exp (t • D) x)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) D t).clm_apply (hasDerivAt_const t x)
  simpa using h

lemma const_of_deriv {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) : f 1 = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0

lemma const_of_deriv_vec {f : ℝ → Vec4} (h : ∀ t, HasDerivAt f 0 t) : f 1 = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0

lemma hasDerivAt_flow' (D : Vec4 →L[ℝ] Vec4) (x : Vec4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • D) x) (exp (t • D) (D x)) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D t).clm_apply (hasDerivAt_const t x)
  simpa using h

lemma fix_of_ker (D : Vec4 →L[ℝ] Vec4) (x : Vec4) (hx : D x = 0) : exp D x = x := by
  have := const_of_deriv_vec (f := fun s : ℝ => exp (s • D) x) (fun t => by
    have := hasDerivAt_flow' D x t
    rwa [hx, map_zero] at this)
  simpa using this

lemma my_pi {φ : ℝ → Vec4} {φ' : Vec4} {t : ℝ} :
    HasDerivAt φ φ' t ↔ ∀ i, HasDerivAt (fun s => φ s i) (φ' i) t := by
  simp only [hasDerivAt_iff_hasFDerivAt]
  rw [hasFDerivAt_pi']
  refine forall_congr' fun i => ?_
  apply iff_of_eq
  congr 1

lemma comp_deriv {U : ℝ → Vec4} {U' : Vec4} {t : ℝ} (h : HasDerivAt U U' t) (i : Fin 4) :
    HasDerivAt (fun s => U s i) (U' i) t := my_pi.1 h i

lemma hasDerivAt_dot {U V : ℝ → Vec4} {U' V' : Vec4} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s => dot4 (U s) (V s)) (dot4 U' (V t) + dot4 (U t) V') t := by
  have u := comp_deriv hU
  have v := comp_deriv hV
  have h := ((((u 0).mul (v 0)).add ((u 1).mul (v 1))).add ((u 2).mul (v 2))).add
    ((u 3).mul (v 3))
  exact h.congr_deriv (by simp only [dot4]; ring)

lemma hasDerivAt_br {U V W : ℝ → Vec4} {U' V' W' : Vec4} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s => a4Bracket (U s) (V s) (W s))
      (a4Bracket U' (V t) (W t) + a4Bracket (U t) V' (W t) + a4Bracket (U t) (V t) W') t := by
  have u := comp_deriv hU
  have v := comp_deriv hV
  have w := comp_deriv hW
  rw [my_pi]
  refine fin4_forall ?_ ?_ ?_ ?_
  · have h := (((u 1).mul (((v 2).mul (w 3)).sub ((v 3).mul (w 2)))).sub
      ((u 2).mul (((v 1).mul (w 3)).sub ((v 3).mul (w 1))))).add
      ((u 3).mul (((v 1).mul (w 2)).sub ((v 2).mul (w 1))))
    exact h.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, b0]; ring)
  · have h := ((((u 0).mul (((v 2).mul (w 3)).sub ((v 3).mul (w 2)))).sub
      ((u 2).mul (((v 0).mul (w 3)).sub ((v 3).mul (w 0))))).add
      ((u 3).mul (((v 0).mul (w 2)).sub ((v 2).mul (w 0))))).neg
    exact h.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, b1]; ring)
  · have h := (((u 0).mul (((v 1).mul (w 3)).sub ((v 3).mul (w 1)))).sub
      ((u 1).mul (((v 0).mul (w 3)).sub ((v 3).mul (w 0))))).add
      ((u 3).mul (((v 0).mul (w 1)).sub ((v 1).mul (w 0))))
    exact h.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, b2]; ring)
  · have h := ((((u 0).mul (((v 1).mul (w 2)).sub ((v 2).mul (w 1)))).sub
      ((u 1).mul (((v 0).mul (w 2)).sub ((v 2).mul (w 0))))).add
      ((u 2).mul (((v 0).mul (w 1)).sub ((v 1).mul (w 0))))).neg
    exact h.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, b3]; ring)

lemma orth (a b x y : Vec4) :
    dot4 (exp (Dl a b) x) (exp (Dl a b) y) = dot4 x y := by
  have := const_of_deriv (f := fun s : ℝ => dot4 (exp (s • Dl a b) x) (exp (s • Dl a b) y))
    (fun t => by
      have h := hasDerivAt_dot (hasDerivAt_flow (Dl a b) x t) (hasDerivAt_flow (Dl a b) y t)
      refine h.congr_deriv ?_
      simp only [Dl_apply]
      rw [skew]; ring)
  simpa using this

lemma fi (a b u v w : Vec4) :
    a4Bracket a b (a4Bracket u v w) = a4Bracket (a4Bracket a b u) v w +
      a4Bracket u (a4Bracket a b v) w + a4Bracket u v (a4Bracket a b w) :=
  isTLB.2.2.2.2.2.2.2.2 a b u v w

lemma brpres (a b u v w : Vec4) :
    exp (Dl a b) (a4Bracket u v w) =
      a4Bracket (exp (Dl a b) u) (exp (Dl a b) v) (exp (Dl a b) w) := by
  set D := Dl a b
  have key := const_of_deriv_vec (f := fun s : ℝ =>
      exp (s • -D) (a4Bracket (exp (s • D) u) (exp (s • D) v) (exp (s • D) w)))
    (fun t => by
      have hB := hasDerivAt_br (hasDerivAt_flow D u t) (hasDerivAt_flow D v t)
        (hasDerivAt_flow D w t)
      have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-D) t).clm_apply hB
      refine h.congr_deriv ?_
      have hc : Commute D (exp (t • -D)) := (((Commute.refl D).neg_right).smul_right t).exp_right
      have hc' := congrArg (fun F : Vec4 →L[ℝ] Vec4 =>
        F (a4Bracket (exp (t • D) u) (exp (t • D) v) (exp (t • D) w))) hc.eq
      simp only [ContinuousLinearMap.mul_apply] at hc'
      simp only [D, Dl_apply, ContinuousLinearMap.mul_apply, _root_.neg_apply] at hc' ⊢
      rw [← fi, hc']
      simp)
  simp only [one_smul, zero_smul, exp_zero, ContinuousLinearMap.one_apply] at key
  rw [← key, exp_cancel_neg]

lemma mu_smul_left (s : ℝ) (a b x : Vec4) : mu (s • a) b x = exp (s • Dl a b) x := by
  simp only [mu, Dl_smul_left]

end OMA.P506523

open OMA.P506523 OMA.S_mo_506523 NormedSpace in
/-- Explicit polynomial identities, and `μ a b = exp (D(a,b))` with flow/derivation arguments. -/
theorem OMA.solution : type_of% @OMA.S_mo_506523.main := by
  refine ⟨isTLB, skew, cubic, ⟨mu, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- left self-distributivity
    intro a b c d x
    have hs : SemiconjBy (exp (Dl a b)) (Dl c d) (Dl (exp (Dl a b) c) (exp (Dl a b) d)) := by
      ext1 y
      simp only [ContinuousLinearMap.mul_apply, Dl_apply]
      exact brpres a b c d y
    have := congrArg (fun F : Vec4 →L[ℝ] Vec4 => F x) hs.exp_right.eq
    simpa [mu] using this
  · intro a b x
    simp only [mu, Dl_swap a b]
    exact exp_neg_cancel _ x
  · intro a x; simp [mu, Dl_self]
  · intro a x
    exact fix_of_ker _ _ (by
      simp only [Dl_apply]; apply vext <;> simp only [b0, b1, b2, b3, Pi.zero_apply] <;> ring)
  · intro b x
    exact fix_of_ker _ _ (by
      simp only [Dl_apply]; apply vext <;> simp only [b0, b1, b2, b3, Pi.zero_apply] <;> ring)
  · intro a b; simp [mu]
  · intro b x; simp [mu, Dl_zero_left]
  · intro a x; simp [mu, Dl_zero_right]
  · intro a b x y; simp [mu]
  · intro c a b x; simp [mu]
  · intro a b x y; exact orth a b x y
  · intro a b u v w; exact brpres a b u v w
  · intro a b x t k
    simp only [mu_smul_left]
    exact comp_deriv (hasDerivAt_flow (Dl a b) x t) k
  · intro a b x k
    have := comp_deriv (hasDerivAt_flow (Dl a b) x 0) k
    simp only [mu_smul_left]
    simpa using this
  · intro a b x s k
    have e : ∀ τ : ℝ, mu (s • a) (τ • b) x = exp (τ • (s • Dl a b)) x := by
      intro τ; simp only [mu, Dl_smul_left, Dl_smul_right, smul_comm τ s]
    simp only [e]
    have := comp_deriv (hasDerivAt_flow (s • Dl a b) x 0) k
    simpa using this
  · intro n br hbr x y a b c
    rw [hbr.2.2.2.2.2.2.2.2 x y a b c]; abel
