import OMAStatements.S_mo_283837
import Mathlib

namespace OMA.P_mo_283837
open OMA.S_mo_283837

variable {A : Type} [CommRing A] {n : ℕ} {e : Matrix (Fin n) (Fin n) A}

lemma fixed (he : e * e = e) {w : Fin n → A}
    (hw : w ∈ LinearMap.range (Matrix.mulVecLin e)) : e.mulVec w = w := by
  obtain ⟨v, rfl⟩ := hw
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, he]

lemma maps {he : e * e = e} (M : CornerRing A n e he) :
    ∀ w ∈ LinearMap.range (Matrix.mulVecLin e),
      Matrix.mulVecLin M.val w ∈ LinearMap.range (Matrix.mulVecLin e) := by
  intro w _
  refine ⟨(M.val * e).mulVec w, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    M.prop]

noncomputable def Phi (he : e * e = e) :
    CornerRing A n e he →+* Module.End A (LinearMap.range (Matrix.mulVecLin e)) where
  toFun M := (Matrix.mulVecLin M.val).restrict (maps M)
  map_one' := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    show e.mulVec w.1 = w.1
    exact fixed he w.2
  map_mul' M N := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    show (M.val * N.val).mulVec w.1 = M.val.mulVec (N.val.mulVec w.1)
    rw [Matrix.mulVec_mulVec]
  map_zero' := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    show (0 : Matrix (Fin n) (Fin n) A).mulVec w.1 = 0
    exact Matrix.zero_mulVec _
  map_add' M N := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    show (M.val + N.val).mulVec w.1 = M.val.mulVec w.1 + N.val.mulVec w.1
    exact Matrix.add_mulVec _ _ _

lemma Phi_apply (he : e * e = e) (M : CornerRing A n e he)
    (w : LinearMap.range (Matrix.mulVecLin e)) : (Phi he M w).1 = M.val.mulVec w.1 := rfl

end OMA.P_mo_283837

open OMA.S_mo_283837 OMA.P_mo_283837 in
/-- A corner matrix acts on the range of e; this is a ring homomorphism, injective because M = M e, and surjective because an endomorphism φ of the range is induced by the matrix of inclusion ∘ φ ∘ projection, which lies in the corner. -/
theorem OMA.solution : type_of% @OMA.S_mo_283837.main := by
  intro A _ n e he
  refine ⟨RingEquiv.ofBijective (Phi he) ⟨?_, ?_⟩⟩
  · intro M N h
    have h2 : ∀ (K : CornerRing A n e he) (v : Fin n → A),
        K.val.mulVec (e.mulVec v) = K.val.mulVec v := by
      intro K v
      rw [Matrix.mulVec_mulVec]
      congr 1
      calc K.val * e = (e * K.val * e) * e := by rw [K.prop]
        _ = e * K.val * (e * e) := by simp only [Matrix.mul_assoc]
        _ = K.val := by rw [he, K.prop]
    have hv : ∀ v, M.val.mulVec v = N.val.mulVec v := by
      intro v
      have h1 := congrArg
        (fun φ : Module.End A (LinearMap.range (Matrix.mulVecLin e)) =>
          (φ ⟨e.mulVec v, ⟨v, rfl⟩⟩).1) h
      have h3 : M.val.mulVec (e.mulVec v) = N.val.mulVec (e.mulVec v) := h1
      rwa [h2, h2] at h3
    have hval : M.val = N.val := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hv]
    cases M
    cases N
    simp only at hval
    subst hval
    rfl
  · intro φ
    obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → A) →ₗ[A] (Fin n → A),
        ∀ v, g v = (φ ((Matrix.mulVecLin e).rangeRestrict v)).1 :=
      ⟨(LinearMap.range (Matrix.mulVecLin e)).subtype ∘ₗ φ ∘ₗ
        (Matrix.mulVecLin e).rangeRestrict, fun _ => rfl⟩
    have hM : ∀ v, (LinearMap.toMatrix' g).mulVec v = g v := fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    have hg1 : ∀ v, g (e.mulVec v) = g v := by
      intro v
      have h1 : (Matrix.mulVecLin e).rangeRestrict (e.mulVec v) =
          (Matrix.mulVecLin e).rangeRestrict v := by
        refine Subtype.ext ?_
        show e.mulVec (e.mulVec v) = e.mulVec v
        rw [Matrix.mulVec_mulVec, he]
      rw [hgdef, hgdef, h1]
    have hg2 : ∀ v, e.mulVec (g v) = g v := fun v => by
      rw [hgdef]
      exact fixed he (φ _).2
    have hprop : e * LinearMap.toMatrix' g * e = LinearMap.toMatrix' g := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hM, hM, hg1, hg2]
    refine ⟨⟨LinearMap.toMatrix' g, hprop⟩, ?_⟩
    refine LinearMap.ext fun w => Subtype.ext ?_
    rw [Phi_apply]
    show (LinearMap.toMatrix' g).mulVec w.1 = (φ w).1
    rw [hM, hgdef]
    have h1 : (Matrix.mulVecLin e).rangeRestrict w.1 = w := Subtype.ext (fixed he w.2)
    rw [h1]
