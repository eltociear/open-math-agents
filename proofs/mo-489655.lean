import OMAStatements.S_mo_489655
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Abel

namespace OMA.P_mo_489655

open OMA.S_mo_489655

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma part1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (almostTangentJ E).comp (almostTangentJ E) = 0 ∧
    LinearMap.range (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
    LinearMap.ker (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
    (∀ K : E × E →ₗ[ℝ] E,
      K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
      IsCompl (LinearMap.ker K) (verticalSubspace E)) ∧
    (∀ H : Submodule ℝ (E × E), IsCompl H (verticalSubspace E) →
      ∃! K : E × E →ₗ[ℝ] E,
        K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ∧
        LinearMap.ker K = H) := by
  have hJ : ∀ z : E × E, (almostTangentJ E : E × E →ₗ[ℝ] E × E) z = (0, z.1) := fun z => rfl
  have hV : ∀ z : E × E, z ∈ verticalSubspace E ↔ z.1 = 0 := fun z => LinearMap.mem_ker
  have hKJ : ∀ K : E × E →ₗ[ℝ] E,
      K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
      ∀ u : E, K (0, u) = u := fun K h u => LinearMap.congr_fun h (u, 0)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun z => ?_
    exact Prod.ext rfl rfl
  · ext z
    rw [hV, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro h
      exact ⟨(z.2, 0), by rw [hJ]; exact Prod.ext h.symm rfl⟩
  · ext z
    rw [hV, LinearMap.mem_ker, hJ]
    constructor
    · intro h
      exact congrArg Prod.snd h
    · intro h
      exact Prod.ext rfl h
  · intro K h
    have hK := hKJ K h
    refine IsCompl.of_eq ?_ ?_
    · refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hz
      have h1' : K z = 0 := LinearMap.mem_ker.1 h1
      have h2' : z.1 = 0 := (hV z).1 h2
      have hz' : z = (0, z.2) := Prod.ext h2' rfl
      have h3 : z.2 = 0 := by
        rw [hz', hK] at h1'
        exact h1'
      exact Prod.ext h2' h3
    · refine Submodule.eq_top_iff'.2 fun z => ?_
      refine Submodule.mem_sup.2 ⟨z - (0, K z), ?_, (0, K z), ?_, sub_add_cancel _ _⟩
      · refine LinearMap.mem_ker.2 ?_
        rw [map_sub, hK, sub_self]
      · exact (hV _).2 rfl
  · intro H hH
    have hm : ∀ u : E, ((0 : E), u) ∈ verticalSubspace E := fun u => (hV _).2 rfl
    let P : E × E →ₗ[ℝ] verticalSubspace E :=
      Submodule.projectionOnto (verticalSubspace E) H hH.symm
    have hP0 : ∀ u : E, P (0, u) = ⟨(0, u), hm u⟩ := fun u =>
      Submodule.projectionOnto_apply_left hH.symm ⟨(0, u), hm u⟩
    have hP1 : ∀ z : E × E, (P z : E × E).1 = 0 := fun z => (hV _).1 (P z).2
    have hPH : ∀ z : E × E, P z = 0 ↔ z ∈ H := fun z =>
      Submodule.projectionOnto_apply_eq_zero_iff hH.symm
    have hsub : ∀ z : E × E, z - (P z : E × E) ∈ H := by
      intro z
      refine (hPH _).1 ?_
      have e : P (P z : E × E) = P z :=
        Submodule.projectionOnto_apply_left hH.symm (P z)
      rw [map_sub, e, sub_self]
    let K : E × E →ₗ[ℝ] E :=
      (LinearMap.snd ℝ E E).comp ((verticalSubspace E).subtype.comp P)
    have hKdef : ∀ z : E × E, K z = (P z : E × E).2 := fun z => rfl
    have hKJ' : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) := by
      refine LinearMap.ext fun z => ?_
      show K (0, z.1) = z.1
      rw [hKdef, hP0]
    have hker : LinearMap.ker K = H := by
      ext z
      rw [LinearMap.mem_ker, hKdef, ← hPH]
      constructor
      · intro h
        exact Subtype.ext (Prod.ext (hP1 z) h)
      · intro h
        rw [h]
        rfl
    refine ⟨K, ⟨hKJ', hker⟩, ?_⟩
    rintro K' ⟨h1, h2⟩
    have hK' := hKJ K' h1
    refine LinearMap.ext fun z => ?_
    have a1 : K' (z - (P z : E × E)) = 0 := by
      have := hsub z
      rw [← h2] at this
      exact LinearMap.mem_ker.1 this
    have a2 : (P z : E × E) = (0, (P z : E × E).2) := Prod.ext (hP1 z) rfl
    have a3 : K' (P z : E × E) = (P z : E × E).2 := by
      rw [a2, hK']
    rw [map_sub, sub_eq_zero] at a1
    rw [a1, a3, hKdef]

lemma part2 (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (p W : E × E) :
    (dombrowskiK Γ p).comp (almostTangentJ E) = tauPush E ∧
    tauPush E (vertLift X p) = 0 ∧
    dombrowskiK Γ p (vertLift X p) = X p.1 ∧
    tauPush E (horizLift Γ X p) = X p.1 ∧
    dombrowskiK Γ p (horizLift Γ X p) = 0 ∧
    W = horizLift Γ (fun _ => tauPush E W) p + vertLift (fun _ => dombrowskiK Γ p W) p := by
  have hK : ∀ a b : E, dombrowskiK Γ p (a, b) = b + Γ p.1 a p.2 := fun a b => rfl
  refine ⟨?_, rfl, ?_, rfl, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun z => ?_
    show dombrowskiK Γ p (0, z.1) = z.1
    rw [hK]
    simp
  · show dombrowskiK Γ p (0, X p.1) = X p.1
    rw [hK]
    simp
  · show dombrowskiK Γ p (X p.1, -Γ p.1 (X p.1) p.2) = 0
    rw [hK]
    simp
  · refine Prod.ext ?_ ?_
    · show W.1 = W.1 + 0
      rw [add_zero]
    · show W.2 = -Γ p.1 W.1 p.2 + dombrowskiK Γ p (W.1, W.2)
      rw [hK]
      abel

lemma part3 (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ × ℝ → E)
    (hγ : ContDiffAt ℝ 2 γ (0, 0))
    (hsym : ∀ u w : E, Γ (γ (0, 0)) u w = Γ (γ (0, 0)) w u) :
    fderiv ℝ (partialS γ) (0, 0) (0, 1) + Γ (γ (0, 0)) (partialT γ (0, 0)) (partialS γ (0, 0)) =
      dombrowskiK Γ (γ (0, 0), partialT γ (0, 0))
        (partialS γ (0, 0), fderiv ℝ (partialT γ) (0, 0) (1, 0)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ γ) (0, 0) :=
    (hγ.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  have hc : ∀ c : ℝ × ℝ, ∀ d : ℝ × ℝ,
      fderiv ℝ (fun st => fderiv ℝ γ st c) (0, 0) d = fderiv ℝ (fderiv ℝ γ) (0, 0) d c := by
    intro c d
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const c ((0 : ℝ), (0 : ℝ)))).fderiv
    rw [h]
    simp
  have hS : fderiv ℝ (partialS γ) (0, 0) (0, 1) = fderiv ℝ (fderiv ℝ γ) (0, 0) (0, 1) (1, 0) :=
    hc (1, 0) (0, 1)
  have hT : fderiv ℝ (partialT γ) (0, 0) (1, 0) = fderiv ℝ (fderiv ℝ γ) (0, 0) (1, 0) (0, 1) :=
    hc (0, 1) (1, 0)
  have e1 := hγ.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  have e2 := hsym (partialT γ (0, 0)) (partialS γ (0, 0))
  have hK : ∀ a b : E, dombrowskiK Γ (γ (0, 0), partialT γ (0, 0)) (a, b)
      = b + Γ (γ (0, 0)) a (partialT γ (0, 0)) := fun a b => rfl
  rw [hK, hS, hT, e1, e2]

lemma fderiv_vert (Y : E → E) (x v : E) (hY : DifferentiableAt ℝ Y x) (a b : E) :
    fderiv ℝ (vertLift Y) (x, v) (a, b) = (0, fderiv ℝ Y x a) := by
  have h1 : HasFDerivAt (fun p : E × E => Y p.1) _ (x, v) :=
    hY.hasFDerivAt.comp (x, v) hasFDerivAt_fst
  have h := (hasFDerivAt_const (0 : E) (x, v)).prodMk h1
  have h' : HasFDerivAt (vertLift Y) _ (x, v) := h
  rw [h'.fderiv]
  simp

lemma fderiv_horiz (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (a b : E) :
    fderiv ℝ (horizLift Γ X) (x, v) (a, b) =
      (fderiv ℝ X x a,
        -(fderiv ℝ Γ x a (X x) v) - Γ x (fderiv ℝ X x a) v - Γ x (X x) b) := by
  have h1 : HasFDerivAt (fun p : E × E => X p.1) _ (x, v) :=
    hX.hasFDerivAt.comp (x, v) hasFDerivAt_fst
  have hG0 := HasFDerivAt.comp (g := Γ) (f := Prod.fst) (x, v) hΓ.hasFDerivAt
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := (x, v)))
  have hG : HasFDerivAt (fun p : E × E => Γ p.1) _ (x, v) := hG0
  have h2 := hG.clm_apply h1
  have h3 := h2.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := (x, v)))
  have h := h1.prodMk h3.neg
  have h' : HasFDerivAt (horizLift Γ X) _ (x, v) := h
  rw [h'.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp
    abel

lemma fderiv_cov (Γ : E → E →L[ℝ] E →L[ℝ] E) (Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (hZ2 : DifferentiableAt ℝ (fderiv ℝ Z) x) (a : E) :
    fderiv ℝ (covDeriv Γ Y Z) x a =
      fderiv ℝ (fderiv ℝ Z) x a (Y x) + fderiv ℝ Z x (fderiv ℝ Y x a) +
        (fderiv ℝ Γ x a (Y x) (Z x) + Γ x (fderiv ℝ Y x a) (Z x) +
          Γ x (Y x) (fderiv ℝ Z x a)) := by
  have h1 := hZ2.hasFDerivAt.clm_apply hY.hasFDerivAt
  have h2 := (hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  have h := h1.add h2
  have h' : HasFDerivAt (covDeriv Γ Y Z) _ x := h
  rw [h'.fderiv]
  simp
  abel

lemma part4 (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x) :
    lieBracket (vertLift X) (vertLift Y) (x, Z x) = 0 ∧
    tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)) = lieBracket X Y x ∧
    lieBracket (horizLift Γ X) (vertLift Y) (x, Z x) = vertLift (covDeriv Γ X Y) (x, Z x) ∧
    dombrowskiK Γ (x, Z x) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)) =
      -riemannCurv Γ X Y Z x ∧
    lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x) =
      horizLift Γ (lieBracket X Y) (x, Z x) -
        vertLift (riemannCurv Γ X Y Z) (x, Z x) := by
  have hZ1 : DifferentiableAt ℝ Z x := hZ.differentiableAt two_ne_zero
  have hZ2 : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (hZ.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  have s := hZ.isSymmSndFDerivAt (by simp) (X x) (Y x)
  have hK : ∀ a b : E, dombrowskiK Γ (x, Z x) (a, b) = b + Γ x a (Z x) := fun a b => rfl
  have hb : lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x) =
      (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x),
        (-(fderiv ℝ Γ x (X x) (Y x) (Z x)) - Γ x (fderiv ℝ Y x (X x)) (Z x)
            - Γ x (Y x) (-Γ x (X x) (Z x))) -
          (-(fderiv ℝ Γ x (Y x) (X x) (Z x)) - Γ x (fderiv ℝ X x (Y x)) (Z x)
            - Γ x (X x) (-Γ x (Y x) (Z x)))) := by
    show fderiv ℝ (horizLift Γ Y) (x, Z x) (X x, -Γ x (X x) (Z x)) -
      fderiv ℝ (horizLift Γ X) (x, Z x) (Y x, -Γ x (Y x) (Z x)) = _
    rw [fderiv_horiz Γ Y x (Z x) hΓ hY, fderiv_horiz Γ X x (Z x) hΓ hX]
    rfl
  have g1 : lieBracket (vertLift X) (vertLift Y) (x, Z x) = 0 := by
    show fderiv ℝ (vertLift Y) (x, Z x) (0, X x) - fderiv ℝ (vertLift X) (x, Z x) (0, Y x) = 0
    rw [fderiv_vert Y x (Z x) hY, fderiv_vert X x (Z x) hX]
    simp
  have g2 : tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)) = lieBracket X Y x := by
    rw [hb]
    rfl
  have g3 : lieBracket (horizLift Γ X) (vertLift Y) (x, Z x) =
      vertLift (covDeriv Γ X Y) (x, Z x) := by
    show fderiv ℝ (vertLift Y) (x, Z x) (X x, -Γ x (X x) (Z x)) -
      fderiv ℝ (horizLift Γ X) (x, Z x) (0, Y x) =
        (0, fderiv ℝ Y x (X x) + Γ x (X x) (Y x))
    rw [fderiv_vert Y x (Z x) hY, fderiv_horiz Γ X x (Z x) hΓ hX]
    refine Prod.ext ?_ ?_
    · simp
    · simp
  have g4 : dombrowskiK Γ (x, Z x) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)) =
      -riemannCurv Γ X Y Z x := by
    have hR : riemannCurv Γ X Y Z x =
        (fderiv ℝ (covDeriv Γ Y Z) x (X x) + Γ x (X x) (covDeriv Γ Y Z x)) -
          (fderiv ℝ (covDeriv Γ X Z) x (Y x) + Γ x (Y x) (covDeriv Γ X Z x)) -
          (fderiv ℝ Z x (lieBracket X Y x) + Γ x (lieBracket X Y x) (Z x)) := rfl
    rw [hb, hK, hR, fderiv_cov Γ Y Z x hΓ hY hZ1 hZ2 (X x),
      fderiv_cov Γ X Z x hΓ hX hZ1 hZ2 (Y x), s]
    simp only [covDeriv, lieBracket, map_sub, map_add, map_neg,
      sub_apply]
    abel
  refine ⟨g1, g2, g3, g4, ?_⟩
  refine Prod.ext ?_ ?_
  · show (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)).1 = lieBracket X Y x - 0
    rw [sub_zero]
    exact g2
  · show (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)).2 =
      -Γ x (lieBracket X Y x) (Z x) - riemannCurv Γ X Y Z x
    have g2' : (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)).1 = lieBracket X Y x := g2
    have g4' : (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)).2 +
        Γ x (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x)).1 (Z x) =
        -riemannCurv Γ X Y Z x := g4
    rw [g2'] at g4'
    rw [eq_sub_of_add_eq g4']
    abel

end OMA.P_mo_489655

/-- Linear algebra for the J/K parts, and the chain/product rule plus symmetry of the second derivative for the bracket identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_489655.main := by
  refine ⟨fun E _ _ => OMA.P_mo_489655.part1 E, fun E _ _ Γ X p W => OMA.P_mo_489655.part2 Γ X p W,
    fun E _ _ Γ γ hγ hsym => OMA.P_mo_489655.part3 Γ γ hγ hsym, ?_⟩
  intro E _ _ Γ X Y Z x v hΓ hX hY hZ hv
  subst hv
  exact OMA.P_mo_489655.part4 Γ X Y Z x hΓ hX hY hZ
