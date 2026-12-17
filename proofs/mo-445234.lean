import OMAStatements.S_mo_445234
import Mathlib

namespace OMA.P_mo_445234

open Set CategoryTheory OMA.S_mo_445234

theorem mv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (e : V ≃ᵃⁱ[ℝ] V) (x y : V) :
    e.linearIsometryEquiv (x - y) = e x - e y := by
  simpa using e.map_vsub x y

theorem indep {ι B : Type*} [Ring B] [Algebra ℂ B] (v : ι → B) (hid : ∀ i, v i * v i = v i)
    (horth : ∀ i j, i ≠ j → v i * v j = 0) (hne : ∀ i, v i ≠ 0) : LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s c hs j hj
  have := congrArg (· * v j) hs
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at this
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [horth i j hij, smul_zero])
    (fun h => absurd hj h), hid] at this
  exact (smul_eq_zero.mp this).resolve_right (hne j)

end OMA.P_mo_445234

open Set CategoryTheory OMA.S_mo_445234 OMA.P_mo_445234 in
/-- Linear parts permute the finite spanning difference set and determine elements (no nontrivial
translations), so G is finite; orthogonal nonzero idempotents in a finite-dimensional algebra are
linearly independent, giving non-injectivity and the finite support set. -/
theorem OMA.solution : type_of% @OMA.S_mo_445234.main := by
  intro V _ _ P G hP hD hspan hG htrans
  have hfin : Finite G := by
    have hDf : Finite (Differences P) := hD.to_subtype
    let F : G → (Differences P → Differences P) := fun g d =>
      ⟨g.val.linearIsometryEquiv d, by
        obtain ⟨K, hK, x, hx, y, hy, hxy⟩ := d.2
        obtain ⟨L, hL, hgL⟩ := hG g K hK
        refine ⟨L, hL, g.val x, hgL x hx, g.val y, hgL y hy, ?_⟩
        rw [← hxy, mv]⟩
    refine Finite.of_injective F ?_
    intro g h hgh
    have hlin : g.val.linearIsometryEquiv.toLinearEquiv.toLinearMap =
        h.val.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
      refine LinearMap.ext_on hspan ?_
      intro d hd
      have := congrArg (fun f => (f ⟨d, hd⟩ : V)) hgh
      simpa [F] using this
    have hL : ∀ x, g.val.linearIsometryEquiv x = h.val.linearIsometryEquiv x := fun x =>
      congrArg (fun f : V →ₗ[ℝ] V => f x) hlin
    let k : G := h⁻¹ * g
    have hk : ∀ x, k.val x = x + k.val 0 := by
      intro x
      have e1 : k.val x - k.val 0 = x := by
        simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, AffineIsometryEquiv.coe_mul,
          AffineIsometryEquiv.coe_inv, Function.comp_apply]
        rw [← mv, ← mv, hL, mv h.val x 0, mv, h.val.symm_apply_apply, h.val.symm_apply_apply]
        simp
      exact sub_eq_iff_eq_add.mp e1
    have := htrans k ⟨k.val 0, hk⟩
    have : g = h := by
      have h2 : h⁻¹ * g = 1 := this
      rw [inv_mul_eq_one] at h2
      exact h2.symm
    exact this
  have hfd : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℂ).symm
  refine ⟨hfin, hfd, ?_⟩
  intro _ A _ u hu0 horth hcomp Φ
  have hid : ∀ x : P, u (𝟙 x) * u (𝟙 x) = u (𝟙 x) := fun x => by rw [hcomp]; simp
  have hΦid : ∀ x : P, Φ (u (𝟙 x)) * Φ (u (𝟙 x)) = Φ (u (𝟙 x)) := fun x => by
    rw [← map_mul, hid]
  have hΦorth : ∀ x y : P, x ≠ y → Φ (u (𝟙 x)) * Φ (u (𝟙 y)) = 0 := fun x y hxy => by
    rw [← map_mul, horth x y hxy, map_zero]
  refine ⟨?_, {x | Φ (u (𝟙 x)) ≠ 0}, ?_, ?_⟩
  · intro hinj
    have hli : LinearIndependent ℂ (fun x : P => Φ (u (𝟙 x))) :=
      indep _ hΦid hΦorth (fun x h => hu0 x (hinj (by rw [h, map_zero])))
    exact hP (Set.finite_coe_iff.mp hli.finite)
  · have hli : LinearIndependent ℂ
        (fun x : ({x | Φ (u (𝟙 x)) ≠ 0} : Set P) => Φ (u (𝟙 x.1))) :=
      indep _ (fun x => hΦid x.1) (fun x y hxy => hΦorth x.1 y.1 (fun h => hxy (Subtype.ext h)))
        (fun x => x.2)
    exact Set.finite_coe_iff.mp hli.finite
  · intro x y f
    have h1 : u f = u (𝟙 x) * u f := by rw [hcomp]; simp
    have h1' : u f = u f * u (𝟙 y) := by rw [hcomp]; simp
    have h2 : u (𝟙 x) = u f * u (Groupoid.inv f) := by rw [hcomp, Groupoid.comp_inv]
    have h3 : u (𝟙 y) = u (Groupoid.inv f) * u f := by rw [hcomp, Groupoid.inv_comp]
    have ax : Φ (u f) ≠ 0 ↔ Φ (u (𝟙 x)) ≠ 0 := by
      constructor
      · intro hf hx; apply hf; rw [h1, map_mul, hx, zero_mul]
      · intro hx hf; apply hx; rw [h2, map_mul, hf, zero_mul]
    have ay : Φ (u f) ≠ 0 ↔ Φ (u (𝟙 y)) ≠ 0 := by
      constructor
      · intro hf hy; apply hf; rw [h1', map_mul, hy, mul_zero]
      · intro hy hf; apply hy; rw [h3, map_mul, hf, mul_zero]
    simp only [Set.mem_setOf_eq]
    exact ⟨ax.symm.trans ay, ax⟩
