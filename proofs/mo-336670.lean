import OMAStatements.S_mo_336670
import Mathlib

namespace OMA.P_mo_336670
open OMA.S_mo_336670

theorem ker_zero {E : ExactCat} {A B : E.Obj} (f : QMor E A B) (hA : A = E.zero)
    (hB : B = E.zero) : f.mid = E.zero ∧ f.ker = E.zero ∧ f.coker = E.zero := by
  subst hA hB
  obtain ⟨mid, ker, coker, epi, mono⟩ := f
  have h1 := E.ses_zero_zero mid coker
  obtain ⟨hm, hc⟩ := h1 (by
    have := mono
    exact this)
  subst hm
  have h2 := E.ses_zero_zero ker E.zero epi
  exact ⟨rfl, h2.1, hc⟩

theorem eval_append {E : ExactCat} (φ : AdditiveInvariant E) (l₁ l₂ : SignedSum E) :
    evalSignedSum φ (l₁ ++ l₂) = evalSignedSum φ l₁ + evalSignedSum φ l₂ := by
  induction l₁ with
  | nil => simp [evalSignedSum]
  | cons p xs ih =>
    rcases p with ⟨X, b⟩
    cases b <;> simp [evalSignedSum, ih] <;> ring

theorem eval_neg {E : ExactCat} (φ : AdditiveInvariant E) (l : SignedSum E) :
    evalSignedSum φ (signedNeg l) = -evalSignedSum φ l := by
  induction l with
  | nil => simp [evalSignedSum, signedNeg]
  | cons p xs ih =>
    rcases p with ⟨X, b⟩
    simp only [signedNeg, List.map_cons] at ih ⊢
    cases b <;> simp [evalSignedSum, ih] <;> ring

theorem eval_sub {E : ExactCat} (φ : AdditiveInvariant E) (x y : K0 E) :
    K0.evalInvariant φ (K0.sub x y) = K0.evalInvariant φ x - K0.evalInvariant φ y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  show evalSignedSum φ (a ++ signedNeg b) = evalSignedSum φ a - evalSignedSum φ b
  rw [eval_append, eval_neg]
  ring

theorem map_sub {V M : ExactCat} (ι : ExactFunctor V M) (x y : K0 V) :
    K0.map ι (K0.sub x y) = K0.sub (K0.map ι x) (K0.map ι y) := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  show Quot.mk _ ((a ++ signedNeg b).map _) = Quot.mk _ (a.map _ ++ signedNeg (b.map _))
  simp only [signedNeg, List.map_append, List.map_map]
  rfl

theorem of_sub {E : ExactCat} {K P X : E.Obj} (h : E.SES K P X) :
    K0.sub (K0.of P) (K0.of K) = K0.of X := by
  apply Quot.sound
  show K0Rel E [(P, true), (K, false)] [(X, true)]
  have s1 : K0Rel E ([(P, true)] ++ [(K, false)]) ([(K, true), (X, true)] ++ [(K, false)]) :=
    K0Rel.app_right _ (K0Rel.ses_rel h)
  have s2 : K0Rel E ([(K, true), (X, true)] ++ [(K, false)])
      ([(X, true), (K, true)] ++ [(K, false)]) :=
    K0Rel.app_right _ (K0Rel.swap _ _)
  have s3 : K0Rel E ([(X, true)] ++ [(K, true), (K, false)]) ([(X, true)] ++ []) :=
    K0Rel.app_left _ (K0Rel.cancel K)
  exact K0Rel.trans s1 (K0Rel.trans s2 s3)

theorem part2 (V M : ExactCat) (ι : ExactFunctor V M) (rk : AdditiveInvariant M)
    (X : M.Obj) (res : FiniteResolution ι X) :
    K0.map ι (resolutionEuler res) = K0.of X ∧
    K0.evalInvariant (pullInvariant ι rk) (resolutionEuler res) = rk.val X := by
  induction res with
  | base P =>
    refine ⟨rfl, ?_⟩
    show rk.val (ι.obj P) + 0 = rk.val (ι.obj P)
    simp
  | step P₀ hP hses resK ih =>
    subst hP
    refine ⟨?_, ?_⟩
    · simp only [resolutionEuler]
      rw [map_sub, ih.1]
      exact of_sub hses
    · simp only [resolutionEuler]
      rw [eval_sub, ih.2]
      have hv := rk.val_ses hses
      show rk.val (ι.obj P₀) + 0 - _ = _
      omega

theorem part3 (M V : ExactCat) (r : QMap M V) (invK0 : M.Obj → K0 V) (T : M.Obj)
    (hc : IsK0Compatible r invK0) (hT : r.obj T = V.zero) : invK0 T = K0.zero V := by
  rw [← hc T]
  have e1 := (ker_zero (r.map (qEpiZero M T)) r.map_zero hT).2.1
  have e2 := (ker_zero (r.map (qMonoZero M T)) r.map_zero hT).2.1
  simp only [qWeight, e1, e2]
  apply Quot.sound
  show K0Rel V [(V.zero, true), (V.zero, false)] []
  exact K0Rel.cancel _

def NE : ExactCat where
  Obj := ℕ × ℕ
  zero := (0, 0)
  SES A B C := B.1 = A.1 + C.1 ∧ B.2 = A.2 + C.2
  ses_zero_left X := by simp
  ses_zero_right X := by simp
  ses_zero_zero A C h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨Prod.ext (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega),
      Prod.ext (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)⟩

def idF : ExactFunctor NE NE where
  obj := id
  map_zero := rfl
  map_ses h := h

def tT : NE.Obj := ((0, 1) : ℕ × ℕ)

def rk1 : AdditiveInvariant NE where
  val X := ((X : ℕ × ℕ).1 : ℤ)
  val_zero := rfl
  val_ses {A B C} h := by
    obtain ⟨h1, -⟩ := h
    simp only [h1]; push_cast; rfl

def rk2 : AdditiveInvariant NE where
  val X := ((X : ℕ × ℕ).2 : ℤ)
  val_zero := rfl
  val_ses {A B C} h := by
    obtain ⟨-, h2⟩ := h
    simp only [h2]; push_cast; rfl

def resT : FiniteResolution idF tT := FiniteResolution.base tT

end OMA.P_mo_336670

open OMA.S_mo_336670 OMA.P_mo_336670 in
/-- Q-morphisms 0 → 0 are forced trivial by ses_zero_zero; resolutions are handled by induction
with explicit K0 relations; the counterexample is ℕ×ℕ with SES B = A + C, T = (0,1), and rank
the first coordinate, the second coordinate witnessing that [T] ≠ 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_336670.main := by
  refine ⟨?_, part2, part3, ?_⟩
  · intro E f g
    obtain ⟨fm, fk, fc⟩ := ker_zero f rfl rfl
    obtain ⟨gm, gk, gc⟩ := ker_zero g rfl rfl
    obtain ⟨mid, ker, coker, epi, mono⟩ := f
    obtain ⟨mid', ker', coker', epi', mono'⟩ := g
    simp only at fm fk fc gm gk gc
    subst fm fk fc gm gk gc
    rfl
  · refine ⟨NE, NE, idF, rk1, tT, resT, ?_, rfl,
      ?_, ?_, ?_⟩
    · intro X
      exact ⟨(FiniteResolution.base X : FiniteResolution idF (idF.obj X))⟩
    · rfl
    · intro h
      have := congrArg (K0.evalInvariant rk2) h
      revert this
      decide
    · intro r invK0 hc hT hr
      have := part3 NE NE r invK0 _ hc hr
      rw [hT] at this
      have h2 := congrArg (K0.evalInvariant rk2) this
      revert h2
      decide
