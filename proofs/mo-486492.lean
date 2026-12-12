import OMAStatements.S_mo_486492
import Mathlib

/-! Expand the energy as a quadruple sum `∑ f_ab f_cd A(a,b,c,d)`; the difference with the trace
formula is a sum of terms antisymmetric under `c ↔ d` (resp. `a ↔ b`) with vanishing diagonal,
which cancel by an involution. Gauge invariance follows from the trace formula. -/

namespace OMA.Sol486492
open OMA.S_mo_486492 Finset

section General
variable {R : Type} [CommRing R] {k : ℕ}

def Y (U : Fin k → Quat R) (e : Quat R) (a b : Fin k) : Quat R :=
  qMul (qMul (qConj (U a)) e) (U b)

abbrev Gm (U : Fin k → Quat R) (a b : Fin k) : R := gramMatrix k U a b

def Ae (U : Fin k → Quat R) (e : Quat R) (a b c d : Fin k) : R :=
  (Y U e a b).re * (Y U e c d).re + (Y U e a b).imI * (Y U e c d).imI +
    (Y U e a b).imJ * (Y U e c d).imJ + (Y U e a b).imK * (Y U e c d).imK

def AA (U : Fin k → Quat R) (a b c d : Fin k) : R :=
  Ae U qI a b c d + Ae U qJ a b c d + Ae U qK a b c d

def WW (U : Fin k → Quat R) (a b c d : Fin k) : R :=
  AA U a b c d - (4 * Gm U b c * Gm U d a - Gm U b a * Gm U d c) -
    3 * (Gm U a c * Gm U b d - Gm U b c * Gm U a d)

lemma invol (F : Fin k → Fin k → R) (h1 : ∀ a b, F a b + F b a = 0) (h2 : ∀ a, F a a = 0) :
    ∑ a, ∑ b, F a b = 0 := by
  rw [← Fintype.sum_prod_type' F]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => h1 p.1 p.2) ?_
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  rintro ⟨a, b⟩ _ hne heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, -⟩ := heq
  exact hne (h2 _)

lemma WW_swap (U : Fin k → Quat R) (a b c d : Fin k) : WW U a b c d + WW U a b d c = 0 := by
  simp only [WW, AA, Ae, Y, Gm, gramMatrix, qMul, qConj, qI, qJ, qK]
  ring

lemma WW_diag (U : Fin k → Quat R) (a b c : Fin k) : WW U a b c c = 0 := by
  simp only [WW, AA, Ae, Y, Gm, gramMatrix, qMul, qConj, qI, qJ, qK]
  ring

lemma normSq_curv (f : Fin k → Fin k → R) (U : Fin k → Quat R) (e : Quat R) :
    qNormSq (adhmCurvComp k f U e) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b * f c d * Ae U e a b c d := by
  simp only [qNormSq, adhmCurvComp, qSum, qScale, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  simp only [Ae, Y]
  ring

lemma rev3 (F : Fin k → Fin k → Fin k → R) :
    ∑ y, ∑ x, ∑ i, F y x i = ∑ i, ∑ y, ∑ x, F y x i := by
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm)]
  rw [Finset.sum_comm]

lemma hT1 (f : Fin k → Fin k → R) (U : Fin k → Quat R) :
    matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b * Gm U b c * (f c d * Gm U d a) := by
  simp only [matTrace, matMul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact rev3 (fun y x i => f a i * gramMatrix k U i y * (f y x * gramMatrix k U x a))

lemma hT2 (f : Fin k → Fin k → R) (U : Fin k → Quat R) :
    (matTrace k (matMul k f (gramMatrix k U))) ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, f c d * Gm U d c * (f a b * Gm U b a) := by
  simp only [matTrace, matMul, pow_two, Finset.sum_mul, Finset.mul_sum]

set_option maxHeartbeats 1000000 in
lemma energy_formula (f : Fin k → Fin k → R) (U : Fin k → Quat R) (hf : ∀ a b, f a b = f b a) :
    adhmEnergyCore k f U =
        4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
        (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
  have hL : adhmEnergyCore k f U = ∑ a, ∑ b, ∑ c, ∑ d, f a b * f c d * AA U a b c d := by
    unfold adhmEnergyCore
    rw [normSq_curv, normSq_curv, normSq_curv]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    simp only [AA]; ring
  rw [hL, hT1, hT2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  have hsplit : ∀ a : Fin k,
      (∑ b, ∑ c, ∑ d, f a b * f c d * AA U a b c d) -
        (4 * ∑ b, ∑ c, ∑ d, f a b * Gm U b c * (f c d * Gm U d a) -
          ∑ b, ∑ c, ∑ d, f c d * Gm U d c * (f a b * Gm U b a)) =
      ∑ b, (f a b * ∑ c, ∑ d, f c d * WW U a b c d) +
        3 * ∑ b, (f a b * ∑ c, ∑ d, f c d * (Gm U a c * Gm U b d - Gm U b c * Gm U a d)) := by
    intro a
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_)))
    simp only [WW]; ring
  rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib]
  have h1 : ∑ a, ∑ b, f a b * ∑ c, ∑ d, f c d * WW U a b c d = 0 := by
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
    rw [invol (fun c d => f c d * WW U a b c d), mul_zero]
    · intro c d
      rw [hf d c, ← mul_add, WW_swap, mul_zero]
    · intro c
      rw [WW_diag, mul_zero]
  have h2 : ∑ a, 3 * ∑ b, f a b * ∑ c, ∑ d, f c d *
      (Gm U a c * Gm U b d - Gm U b c * Gm U a d) = 0 := by
    rw [← Finset.mul_sum]
    rw [invol (fun a b => f a b * ∑ c, ∑ d, f c d *
      (Gm U a c * Gm U b d - Gm U b c * Gm U a d)), mul_zero]
    · intro a b
      rw [hf b a, ← mul_add, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_zero (fun c _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero (fun d _ => by ring)), mul_zero]
    · intro a
      rw [Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by ring)), mul_zero]
  rw [h1, h2, add_zero]

end General

end OMA.Sol486492

namespace OMA.Sol486492
open OMA.S_mo_486492 Finset

lemma part1 {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R) (U : Fin k → Quat R)
    (e : Quat R) (hf : ∀ α β, f α β = f β α) (he : e.re = 0) :
    (adhmCurvComp k f U e).re = 0 := by
  have h : (adhmCurvComp k f U e).re = ∑ a, ∑ b, f a b * (Y U e a b).re := by
    simp [adhmCurvComp, qSum, qScale, Y]
  rw [h]
  obtain ⟨er, ei, ej, ek⟩ := e
  simp only at he
  subst he
  apply invol
  · intro a b
    rw [hf b a, ← mul_add]
    simp only [Y, qMul, qConj]
    ring
  · intro a
    simp only [Y, qMul, qConj]
    ring

lemma re_conj_mul {R : Type} [CommRing R] (x y : Quat R) :
    (qMul (qConj x) y).re = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := by
  simp only [qMul, qConj]; ring

lemma gram_act {R : Type} [CommRing R] (k : ℕ) (O : Fin k → Fin k → R) (U : Fin k → Quat R)
    (a b : Fin k) :
    gramMatrix k (quatVecAct k O U) a b = ∑ c, ∑ d, O a c * O b d * gramMatrix k U c d := by
  simp only [gramMatrix, re_conj_mul, quatVecAct, qSum, qScale, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  ring

lemma mm {R : Type} [CommRing R] (k : ℕ) (A B : Fin k → Fin k → R) :
    matMul k A B = Matrix.of.symm (Matrix.of A * Matrix.of B) := by
  funext a b; simp [matMul, Matrix.mul_apply]

lemma mtr {R : Type} [CommRing R] (k : ℕ) (A : Fin k → Fin k → R) :
    matTrace k A = Matrix.trace (Matrix.of A) := by
  simp [matTrace, Matrix.trace]

lemma mtp {R : Type} [CommRing R] (k : ℕ) (A : Fin k → Fin k → R) :
    Matrix.of (matTransp k A) = (Matrix.of A).transpose := by
  ext a b; simp [matTransp]

lemma part3 {R : Type} [CommRing R] (k : ℕ) (f O : Fin k → Fin k → R) (U : Fin k → Quat R)
    (hf : ∀ α β, f α β = f β α)
    (hO : ∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) :
    adhmEnergyCore k (matMul k (matMul k O f) (matTransp k O)) (quatVecAct k O U) =
        adhmEnergyCore k f U := by
  set Ob := Matrix.of O with hOb
  set Fb := Matrix.of f with hFb
  set Gb := Matrix.of (gramMatrix k U) with hGb
  have hOO : Ob.transpose * Ob = 1 := by
    ext a b
    have := hO a b
    rw [mm, mtp] at this
    simpa [Matrix.one_apply] using this
  have hFs : Fb.transpose = Fb := by ext a b; simp [hFb, hf b a]
  have hf'm : Matrix.of (matMul k (matMul k O f) (matTransp k O)) = Ob * Fb * Ob.transpose := by
    rw [mm, mm, mtp]; simp [hOb, hFb]
  have hf' : ∀ α β, matMul k (matMul k O f) (matTransp k O) α β =
      matMul k (matMul k O f) (matTransp k O) β α := by
    intro α β
    have h1 := congrFun (congrFun (congrArg (fun M => (M : Matrix (Fin k) (Fin k) R)) hf'm) α) β
    have h2 := congrFun (congrFun (congrArg (fun M => (M : Matrix (Fin k) (Fin k) R)) hf'm) β) α
    simp only [Matrix.of_apply] at h1 h2
    rw [h1, h2]
    have : (Ob * Fb * Ob.transpose).transpose = Ob * Fb * Ob.transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hFs,
        Matrix.mul_assoc]
    exact (congrFun (congrFun this α) β).symm.trans (by simp [Matrix.transpose_apply])
  have hG : Matrix.of (gramMatrix k (quatVecAct k O U)) = Ob * Gb * Ob.transpose := by
    ext a b
    rw [Matrix.of_apply, gram_act]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hOb, hGb, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    ring
  rw [energy_formula _ _ hf', energy_formula _ _ hf]
  simp only [mtr, mm, Equiv.apply_symm_apply, mtp, hG]
  simp only [← hOb, ← hFb, ← hGb]
  have key : ∀ X : Matrix (Fin k) (Fin k) R, (Ob * X * Ob.transpose).trace = X.trace := by
    intro X
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hOO, Matrix.one_mul]
  have e1 : Ob * Fb * Ob.transpose * (Ob * Gb * Ob.transpose) = Ob * (Fb * Gb) * Ob.transpose := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ob.transpose Ob, hOO, Matrix.one_mul]
  have e2 : Ob * (Fb * Gb) * Ob.transpose * (Ob * (Fb * Gb) * Ob.transpose) =
      Ob * (Fb * Gb * (Fb * Gb)) * Ob.transpose := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ob.transpose Ob, hOO, Matrix.one_mul]
  rw [e1, e2, key, key]

end OMA.Sol486492

namespace OMA.Sol486492
open OMA.S_mo_486492 Finset

lemma part4 : ∀ (K : Type) [Field K] (b q : Quat K) (lam : K),
      let rSq := qNormSq (qAdd q (qScale (-1) b))
      rSq ≠ 0 → lam * lam + rSq ≠ 0 →
      let u : Quat K := qScale (lam * rSq⁻¹) (qAdd b (qScale (-1) q))
      let U : Fin 1 → Quat K := fun _ => u
      let f : Fin 1 → Fin 1 → K := fun _ _ => (lam * lam + rSq)⁻¹
      let sigSq : K := (1 + qNormSq u)⁻¹
      sigSq * sigSq * adhmEnergyCore 1 f U =
        3 * lam ^ 4 / (lam * lam + rSq) ^ 4 := by
  intro K _ b q lam rSq hr hl u U f sigSq
  have hu : qNormSq u = lam ^ 2 * rSq⁻¹ := by
    have : qNormSq (qAdd b (qScale (-1) q)) = rSq := by
      simp only [rSq, qNormSq, qAdd, qScale]; ring
    have h2 : qNormSq u = (lam * rSq⁻¹) ^ 2 * qNormSq (qAdd b (qScale (-1) q)) := by
      simp only [u, qNormSq, qScale]; ring
    rw [h2, this]
    field_simp
  have hE : adhmEnergyCore 1 f U = 3 * ((lam * lam + rSq)⁻¹ * qNormSq u) ^ 2 := by
    rw [energy_formula f U (fun _ _ => rfl)]
    have hg : gramMatrix 1 U 0 0 = qNormSq u := by
      simp only [gramMatrix, U, re_conj_mul, qNormSq]
    simp only [matTrace, matMul, Fin.sum_univ_one, hg, f]
    ring
  have hs : sigSq = rSq / (rSq + lam ^ 2) := by
    simp only [sigSq, hu]
    have : rSq + lam ^ 2 ≠ 0 := by rw [add_comm, sq]; exact hl
    field_simp
  rw [hE, hs, hu]
  have : rSq + lam ^ 2 ≠ 0 := by rw [add_comm, sq]; exact hl
  rw [show lam * lam + rSq = rSq + lam ^ 2 by ring]
  field_simp

lemma part5 :
    (let U2 : Fin 2 → Quat ℤ := fun α => if α.1 = 0 then ⟨1, 0, 0, 0⟩ else qI
     let f2 : Fin 2 → Fin 2 → ℤ := fun α β => if α = β then 1 else 0
     adhmEnergyCore 2 f2 U2 = 4 ∧
     3 * (matTrace 2 (matMul 2 f2 (gramMatrix 2 U2))) ^ 2 = 12) := by
  decide +kernel

end OMA.Sol486492

theorem OMA.solution : type_of% @OMA.S_mo_486492.main :=
  ⟨fun _ _ k f U e hf he => OMA.Sol486492.part1 k f U e hf he,
   fun _ _ _ f U hf => OMA.Sol486492.energy_formula f U hf,
   fun _ _ k f O U hf hO => OMA.Sol486492.part3 k f O U hf hO,
   OMA.Sol486492.part4, OMA.Sol486492.part5⟩
