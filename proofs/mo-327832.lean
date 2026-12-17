import OMAStatements.S_mo_327832
import Mathlib

namespace OMA.P_mo_327832

open Module OMA.S_mo_327832

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)

theorem Xapp (a c : A) : X B p a c = p (B a c) := rfl

theorem three (hanti : ∀ a b, B a b = -B b a) : IsThreeForm (jac B p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c; simp only [jac]; congr 1; abel
  · intro a b c
    simp only [jac]
    rw [hanti a c, hanti c b, hanti b a]
    simp only [map_neg, map_add]
    ring
  · intro a b c d
    simp only [jac, map_add, LinearMap.add_apply]
    ring
  · intro a b t c
    simp only [jac, map_smul, LinearMap.smul_apply, map_add, smul_eq_mul]
    ring

theorem leib (hanti : ∀ a b, B a b = -B b a) (hL : ∀ a b c, B a (b*c) = b * B a c + c * B a b)
    (a b c d : A) : jac B p a b (c*d) = p c * jac B p a b d + p d * jac B p a b c := by
  simp only [jac]
  rw [hanti (c*d) a, hanti (c*d) (B a b), hanti d a, hanti c a, hanti d (B a b), hanti c (B a b)]
  simp only [hL, map_add, map_neg, map_mul]
  ring

/-- jac as a linear functional in the last slot -/
noncomputable def Jl (hanti : ∀ a b, B a b = -B b a) (a b : A) : A →ₗ[ℝ] ℝ where
  toFun := jac B p a b
  map_add' := (three B p hanti).2.2.1 a b
  map_smul' := fun t c => (three B p hanti).2.2.2 a b t c

theorem jac_sub (hanti : ∀ a b, B a b = -B b a) (a b c c' : A) :
    jac B p a b c - jac B p a b c' = jac B p a b (c - c') :=
  ((Jl B p hanti a b).map_sub c c').symm

theorem Xanti (hanti : ∀ a b, B a b = -B b a) (x c : A) : X B p x c = -X B p c x := by
  rw [Xapp, Xapp, hanti, map_neg]

/-- well-definedness of jac on X-classes -/
theorem jw (hanti : ∀ a b, B a b = -B b a)
    (Z : ∀ a b c, X B p c = 0 → jac B p a b c = 0) (a a' b b' c c' : A)
    (ha : X B p a = X B p a') (hb : X B p b = X B p b') (hc : X B p c = X B p c') :
    jac B p a b c = jac B p a' b' c' := by
  have T := three B p hanti
  have zc : ∀ x y z z', X B p z = X B p z' → jac B p x y z = jac B p x y z' := by
    intro x y z z' h
    have : X B p (z - z') = 0 := by rw [map_sub, h, sub_self]
    have := Z x y _ this
    rw [← jac_sub B p hanti] at this
    linarith
  calc jac B p a b c = jac B p a b c' := zc _ _ _ _ hc
    _ = jac B p c' a b := (T.1 _ _ _).symm
    _ = jac B p c' a b' := zc _ _ _ _ hb
    _ = jac B p b' c' a := (T.1 _ _ _).symm
    _ = jac B p b' c' a' := zc _ _ _ _ ha
    _ = jac B p a' b' c' := (T.1 _ _ _).symm

theorem jac_eq (hanti : ∀ a b, B a b = -B b a) (a b c : A) :
    jac B p a b c = commutator B p a b c - X B p (B a b) c := by
  simp only [jac, OMA.S_mo_327832.commutator, Xapp, LinearMap.comp_apply, LinearMap.sub_apply,
    AlgHom.toLinearMap_apply, map_sub]
  rw [hanti c (B a b), hanti c a]
  simp only [map_add, map_neg, map_sub]
  ring

theorem interp (hanti : ∀ a b, B a b = -B b a) (φ : A →ₗ[ℝ] ℝ)
    (hφ : ∀ c, X B p c = 0 → φ c = 0) (n : ℕ) (h : Fin n → A) :
    ∃ g : A, ∀ i, X B p g (h i) = φ (h i) := by
  let T : A →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => X B p x (h i)
      map_add' := fun x y => by funext i; simp
      map_smul' := fun t x => by funext i; simp }
  by_contra hne
  have hv : (fun i => φ (h i)) ∉ LinearMap.range T := by
    rintro ⟨g, hg⟩
    exact hne ⟨g, fun i => congrFun hg i⟩
  obtain ⟨ψ, hψ, hψT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let c : Fin n → ℝ := fun i => ψ (fun j => if i = j then 1 else 0)
  have hψa : ∀ y, ψ y = ∑ i, y i * c i := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ ψ y]; simp [c]
  have hT0 : ∀ x, ψ (T x) = 0 := by
    intro x
    have : ψ (T x) ∈ (LinearMap.range T).map ψ := ⟨T x, ⟨x, rfl⟩, rfl⟩
    rw [hψT] at this
    simpa using this
  let cc : A := ∑ i, c i • h i
  have hXcc : X B p cc = 0 := by
    ext y
    rw [Xanti B p hanti]
    have := hT0 y
    rw [hψa] at this
    simp only [cc, map_sum, map_smul, smul_eq_mul, LinearMap.zero_apply]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← neg_zero, ← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have := hφ cc hXcc
  simp only [cc, map_sum, map_smul, smul_eq_mul] at this
  apply hψ
  rw [hψa]
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by ring

end OMA.P_mo_327832

open Module OMA.S_mo_327832 OMA.P_mo_327832 in
/-- Direct expansion via antisymmetry and the Leibniz rule; jac = commutator - X(B a b), it descends
to range X exactly when it kills ker X, which by finite-dimensional duality is the interpolation
condition on commutators. -/
theorem OMA.solution : type_of% @OMA.S_mo_327832.main := by
  intro A _ _ B p hanti hL
  have T := three B p hanti
  have XA := Xanti B p hanti
  refine ⟨?_, ?_, T, leib B p hanti hL, ?_⟩
  · intro a v
    constructor
    · intro h; ext b
      have := h b
      rw [XA b a] at this
      linarith
    · rintro rfl b
      rw [XA b a]; ring
  · intro a b c
    simp only [Xapp, hL, map_add, map_mul]
  · set r := (X B p).rangeRestrict
    have hr : Function.Surjective r := LinearMap.surjective_rangeRestrict _
    have hrX : ∀ a a', r a = r a' ↔ X B p a = X B p a' := fun a a' => by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
    have build : (∀ a b c, X B p c = 0 → jac B p a b c = 0) →
        ∃! w : (LinearMap.range (X B p)) → (LinearMap.range (X B p)) →
          (LinearMap.range (X B p)) → ℝ, IsThreeForm w ∧
          ∀ a b c, w (r a) (r b) (r c) = jac B p a b c := by
      intro Z
      let pk : LinearMap.range (X B p) → A := fun α => Classical.choose (hr α)
      have hpk : ∀ α, r (pk α) = α := fun α => Classical.choose_spec (hr α)
      have J := jw B p hanti Z
      have agree : ∀ a b c, jac B p (pk (r a)) (pk (r b)) (pk (r c)) = jac B p a b c :=
        fun a b c => J _ _ _ _ _ _ ((hrX _ _).1 (hpk _)) ((hrX _ _).1 (hpk _))
          ((hrX _ _).1 (hpk _))
      refine ⟨fun α β γ => jac B p (pk α) (pk β) (pk γ), ⟨⟨?_, ?_, ?_, ?_⟩, agree⟩, ?_⟩
      · intro α β γ; exact T.1 _ _ _
      · intro α β γ; exact T.2.1 _ _ _
      · intro α β γ δ
        show jac B p (pk α) (pk β) (pk (γ + δ)) = _
        rw [← T.2.2.1]
        refine J _ _ _ _ _ _ rfl rfl ?_
        rw [← hrX, hpk, map_add, hpk, hpk]
      · intro α β t γ
        show jac B p (pk α) (pk β) (pk (t • γ)) = _
        rw [← T.2.2.2]
        refine J _ _ _ _ _ _ rfl rfl ?_
        rw [← hrX, hpk, map_smul, hpk]
      · rintro w' ⟨-, hw'⟩
        funext α β γ
        rw [← hpk α, ← hpk β, ← hpk γ, hw', hpk, hpk, hpk]
    constructor
    · rintro ⟨w, ⟨hw3, hw⟩, -⟩
      have Z : ∀ a b c, X B p c = 0 → jac B p a b c = 0 := by
        intro a b c hc
        have h0 : r c = 0 := Subtype.ext hc
        rw [← hw, h0]
        have := hw3.2.2.2 (r a) (r b) 0 0
        simpa using this
      intro a b n h
      obtain ⟨g, hg⟩ := interp B p hanti (Jl B p hanti a b)
        (fun c hc => Z a b c hc) n h
      refine ⟨B a b + g, fun i => ?_⟩
      have := hg i
      simp only [Jl, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [map_add, LinearMap.add_apply, this, jac_eq B p hanti]
      ring
    · intro H
      apply build
      intro a b c hc
      obtain ⟨f, hf⟩ := H a b 1 (fun _ => c)
      have h1 := hf 0
      rw [XA, hc] at h1
      rw [jac_eq B p hanti, ← h1, XA, hc]
      simp
