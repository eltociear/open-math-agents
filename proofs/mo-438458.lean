import OMAStatements.S_mo_438458
import Mathlib

namespace OMA.P_mo_438458
open OMA.S_mo_438458 MeasureTheory Polynomial

theorem det_one_add {R ι : Type} [CommRing R] [IsReduced R] [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι R) (hN : IsNilpotent N) : (1 + N).det = 1 := by
  have hu := Matrix.isUnit_charpolyRev_of_isNilpotent hN
  obtain ⟨_, hnil⟩ := Polynomial.isUnit_iff'.mp hu
  have h0 : N.charpolyRev /ₘ X = 0 := by
    ext i
    simp only [coeff_zero]
    exact IsReduced.eq_zero _ ((Polynomial.isNilpotent_iff.mp hnil) i)
  have hp : N.charpolyRev = C (eval 0 N.charpolyRev) + X * (N.charpolyRev /ₘ X) := by
    conv_lhs => rw [← modByMonic_add_div N.charpolyRev X]
    simp [modByMonic_X]
  rw [h0, Matrix.eval_charpolyRev, mul_zero, add_zero, map_one] at hp
  have he : eval (-1) N.charpolyRev = (1 + N).det := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← he, hp, eval_one]

theorem det_restrict_eq_one {R W : Type} [CommRing R] [IsReduced R] [AddCommGroup W] [Module R W]
    (L : Submodule R W) [Module.Free R L] [Module.Finite R L] (P : Module.End R W)
    (hp : ∀ v ∈ L, P v ∈ L) (hn : IsNilpotent (P - 1)) :
    LinearMap.det (P.restrict hp) = 1 := by
  have h' : Set.MapsTo (P - 1 : Module.End R W) (L : Set W) (L : Set W) := fun v hv => by simpa using L.sub_mem (hp v hv) hv
  have hf : IsNilpotent (P.restrict hp - 1) := by
    have := Module.End.isNilpotent.restrict h' hn
    convert this using 1
    ext x; simp; rfl
  classical
  let b := Module.Free.chooseBasis R L
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b (P.restrict hp) = 1 + LinearMap.toMatrix b b (P.restrict hp - 1) := by
    simp [map_sub]
  rw [this]
  exact det_one_add _ ((LinearMap.isNilpotent_toMatrix_iff b _).mpr hf)

theorem prodMap_pow' {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (f g : Module.End R V) (n : ℕ) :
    (LinearMap.prodMap f g) ^ n = LinearMap.prodMap (f ^ n) (g ^ n) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; ext <;> simp

theorem prod_nil {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (a b : V ≃ₗ[R] V)
    (ha : IsNilpotent (a.toLinearMap - 1 : Module.End R V))
    (hb : IsNilpotent (b.toLinearMap - 1 : Module.End R V)) :
    IsNilpotent ((LinearEquiv.prodCongr a b).toLinearMap - 1 : Module.End R (V × V)) := by
  obtain ⟨m1, h1⟩ := ha
  obtain ⟨m2, h2⟩ := hb
  have eq : ((LinearEquiv.prodCongr a b).toLinearMap - 1 : Module.End R (V × V)) =
      LinearMap.prodMap (a.toLinearMap - 1) (b.toLinearMap - 1) := by
    ext x <;> simp
  rw [eq]
  refine ⟨m1 + m2, ?_⟩
  rw [prodMap_pow', pow_eq_zero_of_le (by omega) h1, pow_eq_zero_of_le (by omega) h2,
    LinearMap.prodMap_zero]

theorem conj_nil {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (c : W ≃ₗ[R] W)
    (N : Module.End R W) (hN : IsNilpotent N) :
    IsNilpotent (c.toLinearMap * N * c.symm.toLinearMap : Module.End R W) := by
  obtain ⟨k, hk⟩ := hN
  have hBA : (c.symm.toLinearMap * c.toLinearMap : Module.End R W) = 1 := by
    ext x; simp
  have key : ∀ j : ℕ, (c.toLinearMap * N * c.symm.toLinearMap : Module.End R W) ^ j =
      c.toLinearMap * N ^ j * c.symm.toLinearMap := by
    intro j
    induction j with
    | zero => ext x; simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc c.symm.toLinearMap c.toLinearMap (N * c.symm.toLinearMap), hBA, one_mul]
  exact ⟨k, by rw [key, hk]; simp⟩

instance redA (k : Type) [Field k] [NumberField k] : IsReduced (Adeles k) := by
  constructor
  rintro ⟨a, b⟩ ⟨n, hn⟩
  have ha : a ^ n = 0 := congrArg Prod.fst hn
  have hb : b ^ n = 0 := congrArg Prod.snd hn
  have ha' : a = 0 := by
    have : IsReduced (NumberField.InfiniteAdeleRing k) :=
      (inferInstance : IsReduced (Π v : NumberField.InfinitePlace k, v.Completion))
    exact IsReduced.eq_zero a ⟨n, ha⟩
  have hb' : b = 0 := by
    have : IsReduced (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k) :=
      isReduced_of_injective
        (RingHom.pi fun v => RestrictedProduct.evalRingHom
          (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k) =>
            v.adicCompletion k) v :
          IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k →+* _)
        (by intro x y h; exact Subtype.ext (funext fun v => congrFun h v))
    exact IsReduced.eq_zero b ⟨n, hb⟩
  rw [ha', hb']
  rfl

end OMA.P_mo_438458

open OMA.P_mo_438458 MeasureTheory in
/-- The conjugated unipotent element restricts to a unipotent map of the free module L over the reduced adele ring, so its determinant is 1; the section identity follows, and Fubini (integral_prod_mul) splits the inner integral. -/
theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk h₁ h₂ hStab modulus hModulus
    ω hω f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  have hdet : ∀ (n₁ : N₁) (n₂ : N₂), modulus (OMA.S_mo_438458.detOn L
      (γ * embed (n₁.val, n₂.val) * γ⁻¹).val (hStab n₁ n₂)) = 1 := by
    intro n₁ n₂
    rw [← hModulus]
    congr 1
    unfold OMA.S_mo_438458.detOn
    apply det_restrict_eq_one
    have he : IsNilpotent ((embed (n₁.val, n₂.val)).val.toLinearMap - 1 :
        Module.End _ (V × V)) := by
      rw [hEmbed]
      exact prod_nil _ _ (h₁ n₁) (h₂ n₂)
    have eq : ((γ * embed (n₁.val, n₂.val) * γ⁻¹).val.toLinearMap - 1 : Module.End _ (V × V)) =
        γ.val.toLinearMap * ((embed (n₁.val, n₂.val)).val.toLinearMap - 1) *
          γ.val.symm.toLinearMap := by
      ext x <;> simp
    rw [eq]
    exact conj_nil _ _ he
  have hinv : ∀ (n₁ : N₁) (n₂ : N₂) (x : H),
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x) := by
    intro n₁ n₂ x
    have := hSection (γ * embed (n₁.val, n₂.val) * γ⁻¹) (γ * x) (hStab n₁ n₂)
    rw [hdet, hω, one_mul] at this
    rw [← this]
    congr 1
    group
  refine ⟨hdet, hinv, ?_⟩
  congr 1
  funext m
  have hc : ∀ n : OMA.S_mo_438458.LeftQuot N₁k × OMA.S_mo_438458.LeftQuot N₂k,
      f (γ * embed (n.1.out.val, n.2.out.val) * embed m.out.val * embed (g₁, g₂)) =
        f (γ * embed m.out.val * embed (g₁, g₂)) := by
    intro n
    have := hinv n.1.out n.2.out (embed m.out.val * embed (g₁, g₂))
    simpa only [mul_assoc] using this
  simp_rw [hc]
  rw [integral_const_mul]
  congr 1
  exact integral_prod_mul
    (fun n₁ : OMA.S_mo_438458.LeftQuot N₁k => φ₁ (n₁.out.val * m.out.val.1 * g₁))
    (fun n₂ : OMA.S_mo_438458.LeftQuot N₂k => φ₂ (n₂.out.val * m.out.val.2 * g₂))
