import OMAStatements.S_mo_363942
import Mathlib

namespace OMA.P_mo_363942

theorem a1 (R L A : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]
    [LieRingModule L A] [LieModule R L A]
    (hL : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) :
    (∀ x : L, ⁅x, (1 : A)⁆ = 0) ∧
    (∃! ρ : L →ₗ⁅R⁆ Derivation R A A, ∀ (x : L) (a : A), ρ x a = ⁅x, a⁆) ∧
    (∃ S : Subalgebra R A, (S : Set A) = {a : A | ∀ x : L, ⁅x, a⁆ = 0}) := by
  have h1 : ∀ x : L, ⁅x, (1 : A)⁆ = 0 := by
    intro x
    have h := hL x 1 1
    simp only [mul_one, one_mul] at h
    linear_combination -h
  refine ⟨h1, ⟨{ toFun := fun x =>
                    { toLinearMap := LieModule.toEnd R L A x
                      map_one_eq_zero' := h1 x
                      leibniz' := fun a b => by
                        show ⁅x, a * b⁆ = a • ⁅x, b⁆ + b • ⁅x, a⁆
                        rw [hL, smul_eq_mul, smul_eq_mul]; ring }
                 map_add' := fun x y => Derivation.ext (fun a => add_lie x y a)
                 map_smul' := fun t x => Derivation.ext (fun a => smul_lie t x a)
                 map_lie' := fun {x y} => Derivation.ext (fun a => by
                    rw [Derivation.commutator_apply]
                    exact lie_lie x y a) }, fun x a => rfl, fun ρ' h' => ?_⟩, ?_⟩
  · exact LieHom.ext (fun x => Derivation.ext (fun a => h' x a))
  · exact ⟨{ carrier := {a : A | ∀ x : L, ⁅x, a⁆ = 0}
             mul_mem' := fun ha hb x => by rw [hL, ha x, hb x, zero_mul, mul_zero, add_zero]
             one_mem' := h1
             add_mem' := fun ha hb x => by rw [lie_add, ha x, hb x, add_zero]
             zero_mem' := fun x => lie_zero x
             algebraMap_mem' := fun r x => by
               rw [Algebra.algebraMap_eq_smul_one]
               exact (lie_smul r x (1 : A)).trans (by rw [h1, smul_zero]) }, rfl⟩

theorem a2 (R L A : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]
    (ρ : L →ₗ⁅R⁆ Derivation R A A) :
    ∃ (h1 : LieRingModule L A) (_ : @LieModule R L A _ _ _ _ _ h1),
      (∀ (x : L) (a : A), @Bracket.bracket L A h1.toBracket x a = ρ x a) ∧
      (∀ (x : L) (a b : A),
        @Bracket.bracket L A h1.toBracket x (a * b) =
          @Bracket.bracket L A h1.toBracket x a * b +
          a * @Bracket.bracket L A h1.toBracket x b) := by
  let h1 : LieRingModule L A :=
    { bracket := fun x a => ρ x a
      add_lie := fun x y a => by
        show ρ (x + y) a = ρ x a + ρ y a
        rw [map_add]; rfl
      lie_add := fun x a b => by
        show ρ x (a + b) = ρ x a + ρ x b
        exact map_add _ _ _
      leibniz_lie := fun x y a => by
        show ρ x (ρ y a) = ρ ⁅x, y⁆ a + ρ y (ρ x a)
        rw [LieHom.map_lie, Derivation.commutator_apply]; abel }
  refine ⟨h1, ⟨fun t x a => ?_, fun t x a => ?_⟩, fun x a => rfl, fun x a b => ?_⟩
  · show ρ (t • x) a = t • ρ x a
    rw [map_smul]; rfl
  · show ρ x (t • a) = t • ρ x a
    exact Derivation.map_smul _ _ _
  · show ρ x (a * b) = ρ x a * b + a * ρ x b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem dprod (R L A B : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (ρA : L →ₗ⁅R⁆ Derivation R A A) (ρB : L →ₗ⁅R⁆ Derivation R B B) :
    ∃ ρ : L →ₗ⁅R⁆ Derivation R (A × B) (A × B),
      ∀ (x : L) (a : A) (b : B), ρ x (a, b) = (ρA x a, ρB x b) := by
  refine ⟨{ toFun := fun x =>
              { toLinearMap := (ρA x).toLinearMap.prodMap (ρB x).toLinearMap
                map_one_eq_zero' := by
                  show ((ρA x) 1, (ρB x) 1) = 0
                  rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero]; rfl
                leibniz' := fun p q => by
                  apply Prod.ext
                  · show ρA x (p.1 * q.1) = p.1 • ρA x q.1 + q.1 • ρA x p.1
                    exact Derivation.leibniz _ _ _
                  · show ρB x (p.2 * q.2) = p.2 • ρB x q.2 + q.2 • ρB x p.2
                    exact Derivation.leibniz _ _ _ }
            map_add' := fun x y => Derivation.ext (fun p => by
              apply Prod.ext
              · show ρA (x + y) p.1 = ρA x p.1 + ρA y p.1
                rw [map_add]; rfl
              · show ρB (x + y) p.2 = ρB x p.2 + ρB y p.2
                rw [map_add]; rfl)
            map_smul' := fun t x => Derivation.ext (fun p => by
              apply Prod.ext
              · show ρA (t • x) p.1 = t • ρA x p.1
                rw [map_smul]; rfl
              · show ρB (t • x) p.2 = t • ρB x p.2
                rw [map_smul]; rfl)
            map_lie' := fun {x y} => Derivation.ext (fun p => by
              rw [Derivation.commutator_apply]
              apply Prod.ext
              · show ρA ⁅x, y⁆ p.1 = ρA x (ρA y p.1) - ρA y (ρA x p.1)
                rw [LieHom.map_lie, Derivation.commutator_apply]
              · show ρB ⁅x, y⁆ p.2 = ρB x (ρB y p.2) - ρB y (ρB x p.2)
                rw [LieHom.map_lie, Derivation.commutator_apply]) }, fun x a b => rfl⟩

section poly
open MvPolynomial
variable (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ]

instance endLie : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing

theorem key (S : Module.End R (σ → R)) (v : σ → R) :
    (∑ l : σ, (S v) l • (X l : MvPolynomial σ R)) =
      ∑ i : σ, v i • ∑ l : σ, (S (Pi.single i 1)) l • (X l : MvPolynomial σ R) := by
  have e : S v = ∑ i : σ, v i • S (Pi.single i 1) := by
    rw [LinearMap.pi_apply_eq_sum_univ S v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hs : (fun j : σ => if i = j then (1 : R) else 0) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [hs]
  rw [e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  exact Finset.sum_comm

theorem coeff_lin (a : σ → R) (l : σ) :
    MvPolynomial.coeff (Finsupp.single l 1) (∑ i : σ, a i • (X i : MvPolynomial σ R)) = a l := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_X, Finsupp.single_left_inj]

omit [DecidableEq σ] in
theorem dsum (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (a : σ → R) :
    D (∑ i : σ, a i • (X i : MvPolynomial σ R)) = ∑ i : σ, a i • D (X i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => D.map_smul (a i) (X i))

/-- The linear vector field attached to an endomorphism. -/
noncomputable def phi : Module.End R (σ → R) →ₗ⁅R⁆
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) where
  toFun := fun T => MvPolynomial.mkDerivation R
    (fun j => ∑ i : σ, (T (Pi.single j 1) i) • (X i : MvPolynomial σ R))
  map_add' := fun S T => by
    apply MvPolynomial.derivation_ext
    intro j
    simp only [Derivation.add_apply, MvPolynomial.mkDerivation_X, LinearMap.add_apply,
      Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun t T => by
    apply MvPolynomial.derivation_ext
    intro j
    simp only [Derivation.smul_apply, MvPolynomial.mkDerivation_X, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
  map_lie' := fun {S T} => by
    apply MvPolynomial.derivation_ext
    intro j
    rw [Derivation.commutator_apply, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X,
      MvPolynomial.mkDerivation_X, dsum, dsum]
    simp only [MvPolynomial.mkDerivation_X]
    rw [← key R σ S (T (Pi.single j 1)), ← key R σ T (S (Pi.single j 1)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← sub_smul]
    rfl

theorem phi_X (T : Module.End R (σ → R)) (j : σ) :
    phi R σ T (X j) = ∑ i : σ, (T (Pi.single j 1) i) • (X i : MvPolynomial σ R) :=
  MvPolynomial.mkDerivation_X _ _ _

theorem partC (Φ : Module.End R (σ → R) →ₗ⁅R⁆
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hΦ : ∀ (T : Module.End R (σ → R)) (j : σ),
      Φ T (X j) = ∑ i : σ, (T (Pi.single j 1) i) • (X i : MvPolynomial σ R)) :
    Function.Injective Φ ∧
    (∀ (T : Module.End R (σ → R)) (r : R), Φ T (MvPolynomial.C r) = 0) ∧
    (∀ j : σ, Φ (1 : Module.End R (σ → R)) (X j) = X j) ∧
    (∀ (L : Type) [LieRing L] [LieAlgebra R L] (ψ : L →ₗ⁅R⁆ Module.End R (σ → R)),
      ∃ ρ : L →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
        ∀ (x : L) (j : σ),
          ρ x (X j) = ∑ i : σ, (ψ x (Pi.single j 1) i) • (X i : MvPolynomial σ R)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S T hST
    have hc : ∀ j l : σ, S (Pi.single j 1) l = T (Pi.single j 1) l := by
      intro j l
      have h := congrArg (fun D => MvPolynomial.coeff (Finsupp.single l 1) (D (X j))) hST
      simp only [hΦ, coeff_lin] at h
      exact h
    apply LinearMap.ext
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ S v, LinearMap.pi_apply_eq_sum_univ T v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hs : (fun j : σ => if i = j then (1 : R) else 0) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [hs]
    congr 1
    funext l
    exact hc i l
  · intro T r
    rw [← MvPolynomial.algebraMap_eq]
    exact Derivation.map_algebraMap _ r
  · intro j
    rw [hΦ]
    simp [Pi.single_apply]
  · intro L _ _ ψ
    exact ⟨Φ.comp ψ, fun x j => hΦ (ψ x) j⟩

theorem partB :
    ∃! Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
      ∀ (T : Module.End R (σ → R)) (j : σ),
        Φ T (X j) = ∑ i : σ, (T (Pi.single j 1) i) • (X i : MvPolynomial σ R) := by
  refine ⟨phi R σ, phi_X R σ, fun Φ' h => ?_⟩
  apply LieHom.ext
  intro T
  apply MvPolynomial.derivation_ext
  intro j
  rw [h, phi_X]

end poly

end OMA.P_mo_363942

open OMA.P_mo_363942 in
/-- The action is packaged as a Lie homomorphism into derivations using the Leibniz rule; on polynomial rings the homomorphism is built from the universal property of derivations and checked on the variables; products act componentwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_363942.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R L A _ _ _ _ _
    refine ⟨?_, a2 R L A⟩
    intro _ _ hL
    exact a1 R L A hL
  · intro R σ _ _ _
    exact partB R σ
  · intro R σ _ _ _ Φ hΦ
    exact partC R σ Φ hΦ
  · intro R L A B _ _ _ _ _ _ _ ρA ρB
    exact dprod R L A B ρA ρB
