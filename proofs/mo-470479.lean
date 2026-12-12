import OMAStatements.S_mo_470479
import Mathlib

open Polynomial

namespace OMA.P_mo_470479
open OMA.S_mo_470479

theorem partA (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ t : K, nodalCubic K (nodalNorm t)) ∧
    (∀ p : K × K, nodalCubic K p → p ≠ (0, 0) → ∃! t : K, nodalNorm t = p) ∧
    (∀ t : K, nodalNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
    (1 : K) ≠ -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    change (t * (t ^ 2 - 1)) ^ 2 = (t ^ 2 - 1) ^ 2 * (t ^ 2 - 1 + 1)
    ring
  · rintro ⟨x, y⟩ h hp
    have h' : y ^ 2 = x ^ 2 * (x + 1) := h
    have hx : x ≠ 0 := by
      rintro rfl
      apply hp
      have : y = 0 := by
        have : y ^ 2 = 0 := by rw [h']; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      rw [this]
    have hsq : (y / x) ^ 2 - 1 = x := by
      rw [div_pow, h']
      field_simp
      ring
    refine ⟨y / x, ?_, ?_⟩
    · change ((y / x) ^ 2 - 1, y / x * ((y / x) ^ 2 - 1)) = (x, y)
      rw [hsq]
      congr 1
      field_simp
    · intro t ht
      have ht' : (t ^ 2 - 1, t * (t ^ 2 - 1)) = (x, y) := ht
      have e1 : t ^ 2 - 1 = x := congrArg Prod.fst ht'
      have e2 : t * (t ^ 2 - 1) = y := congrArg Prod.snd ht'
      rw [e1] at e2
      exact eq_div_of_mul_eq hx e2
  · intro t
    constructor
    · intro ht
      have ht' : (t ^ 2 - 1, t * (t ^ 2 - 1)) = ((0 : K), (0 : K)) := ht
      have e1 : t ^ 2 - 1 = 0 := congrArg Prod.fst ht'
      have : (t - 1) * (t + 1) = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h
      · left
        exact sub_eq_zero.1 h
      · right
        exact eq_neg_of_add_eq_zero_left h
    · rintro (rfl | rfl)
      · change (((1 : K)) ^ 2 - 1, (1 : K) * ((1 : K) ^ 2 - 1)) = ((0 : K), (0 : K))
        norm_num
      · change (((-1 : K)) ^ 2 - 1, (-1 : K) * ((-1 : K) ^ 2 - 1)) = ((0 : K), (0 : K))
        norm_num
  · intro h
    apply h2
    linear_combination h

/-- The locus where two ring maps agree after all scalings, as a subspace. -/
def eqSub {k B Ω : Type*} [Field k] [CommRing B] [Field Ω] (sB : k →+* B)
    (φ ψ : B →+* Ω) : @Submodule k B _ _ (Module.compHom B sB) :=
  letI : Module k B := Module.compHom B sB
  { carrier := {b | ∀ c : k, φ (sB c * b) = ψ (sB c * b)}
    add_mem' := by
      intro a b ha hb c
      rw [mul_add, map_add, map_add, ha c, hb c]
    zero_mem' := by
      intro c
      simp
    smul_mem' := by
      intro c' b hb c
      change φ (sB c * (sB c' * b)) = ψ (sB c * (sB c' * b))
      rw [← mul_assoc, ← map_mul]
      exact hb (c * c') }

theorem partB (k A B Ω : Type*) [Field k] [Infinite k] [CommRing A] [CommRing B] [Field Ω]
    (ι : A →+* B) (sB : k →+* B) (sΩ : k →+* Ω) (d : ℕ)
    (hmb : SatisfiesMonicBound ι d) (S : Finset (B →+* Ω))
    (h1 : ∀ φ ∈ S, φ.comp sB = sΩ)
    (h2 : ∀ φ ∈ S, ∀ ψ ∈ S, φ.comp ι = ψ.comp ι) : S.card ≤ d := by
  classical
  let _ : Module k B := Module.compHom B sB
  rcases S.eq_empty_or_nonempty with rfl | ⟨φ₀, hφ₀⟩
  · simp
  let T : Finset ((B →+* Ω) × (B →+* Ω)) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let s : Finset (Subspace k B) := T.image (fun p => eqSub sB p.1 p.2)
  have hs : (⊤ : Subspace k B) ∉ s := by
    intro htop
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 htop
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    apply hne
    apply RingHom.ext
    intro b
    have hb : b ∈ eqSub sB p.1 p.2 := by
      rw [hpe]
      exact Submodule.mem_top
    have := hb 1
    simpa using this
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  have hinj : Set.InjOn (fun φ : B →+* Ω => φ b) (S : Set (B →+* Ω)) := by
    intro φ hφ ψ hψ hval
    by_contra hne
    apply hb
    have hmem : (φ, ψ) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hφ, hψ⟩, hne⟩
    refine Set.mem_iUnion₂.2 ⟨eqSub sB φ ψ, Finset.mem_image.2 ⟨(φ, ψ), hmem, rfl⟩, ?_⟩
    intro c
    have e1 : φ (sB c) = sΩ c := by rw [← h1 φ hφ]; rfl
    have e2 : ψ (sB c) = sΩ c := by rw [← h1 ψ hψ]; rfl
    have hval' : φ b = ψ b := hval
    rw [map_mul, map_mul, e1, e2, hval']
  obtain ⟨P, hmon, hdeg, hroot⟩ := hmb b
  have hQmon : (P.map (φ₀.comp ι)).Monic := hmon.map _
  have hQ0 : P.map (φ₀.comp ι) ≠ 0 := hQmon.ne_zero
  have hsub : S.image (fun φ : B →+* Ω => φ b) ⊆ (P.map (φ₀.comp ι)).roots.toFinset := by
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, eval_map, h2 φ₀ hφ₀ φ hφ,
      ← hom_eval₂, hroot, map_zero]
  calc S.card = (S.image (fun φ : B →+* Ω => φ b)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.map (φ₀.comp ι)).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (P.map (φ₀.comp ι)).roots := Multiset.toFinset_card_le _
    _ ≤ (P.map (φ₀.comp ι)).natDegree := card_roots' _
    _ ≤ P.natDegree := natDegree_map_le
    _ ≤ d := hdeg

theorem partC (K : Type*) [Field K] [DecidableEq K] (d : ℕ) :
    (∀ (f : Polynomial K), f ≠ 0 → f.natDegree ≤ d →
      ∀ (R : Finset K), (∀ x ∈ R, f.eval x = 0) → R.card ≤ d) ∧
    (∀ (c : K), c ≠ 0 → ∀ (r : Fin d → K),
      (Finset.univ.image r).card = d ↔
        AreCoprimePoly (splitPoly c r) (Polynomial.derivative (splitPoly c r))) := by
  constructor
  · intro f hf hdeg R hR
    have hsub : R ⊆ f.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hf]
      exact hR x hx
    calc R.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' _
      _ ≤ d := hdeg
  · intro c hc r
    have hu : IsUnit (C c : K[X]) := isUnit_C.2 (IsUnit.mk0 c hc)
    have key : AreCoprimePoly (splitPoly c r) (Polynomial.derivative (splitPoly c r)) ↔
        Function.Injective r := by
      have hd : Polynomial.derivative (splitPoly c r) =
          C c * Polynomial.derivative (∏ i : Fin d, (X - C (r i))) := derivative_C_mul _ _
      rw [hd]
      change IsCoprime (C c * ∏ i : Fin d, (X - C (r i)))
        (C c * Polynomial.derivative (∏ i : Fin d, (X - C (r i)))) ↔ _
      rw [isCoprime_mul_unit_left hu]
      exact separable_prod_X_sub_C_iff
    rw [key]
    constructor
    · intro h
      have h' : (Finset.univ.image r).card = (Finset.univ : Finset (Fin d)).card := by
        rw [h, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_image_iff.1 h'
      intro a b hab
      exact this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
    · intro h
      rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

theorem partD (K : Type*) [Field K] [DecidableEq K] (d : ℕ) (hd1 : 1 ≤ d) (hdK : (d : K) ≠ 0) :
    (∀ (c : K), c ^ d ≠ 1 →
      AreCoprimePoly (fermatSlice d c) (Polynomial.derivative (fermatSlice d c)) ∧
      ∀ (u ζ : K), u ^ d = 1 - c ^ d → ζ ^ d = 1 →
        (∀ m : ℕ, 0 < m → m < d → ζ ^ m ≠ 1) →
        (∀ x : K, (fermatSlice d c).eval x = 0 ↔
          ∃ i : Fin d, x = u * ζ ^ (i : ℕ)) ∧
        (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d) ∧
    (2 ≤ d → ∀ (c : K), c ^ d = 1 →
      fermatSlice d c ≠ 0 ∧ ∀ x : K, (fermatSlice d c).eval x = 0 ↔ x = 0) := by
  have hev : ∀ c x : K, (fermatSlice d c).eval x = x ^ d - (1 - c ^ d) := by
    intro c x
    simp [fermatSlice]
  constructor
  · intro c hc
    have hne : (1 : K) - c ^ d ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    refine ⟨separable_X_pow_sub_C (1 - c ^ d) hdK hne, ?_⟩
    intro u ζ hu hζ hm
    have hprim : IsPrimitiveRoot ζ d := IsPrimitiveRoot.mk_of_lt ζ (by omega) hζ hm
    have : NeZero d := ⟨by omega⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hu
      exact hne hu.symm
    constructor
    · intro x
      rw [hev, ← hu, sub_eq_zero]
      constructor
      · intro hx
        have h1 : (x / u) ^ d = 1 := by
          rw [div_pow, hx, div_self (pow_ne_zero _ hu0)]
        obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one h1
        refine ⟨⟨i, hi⟩, ?_⟩
        change x = u * ζ ^ i
        rw [hi']
        field_simp
      · rintro ⟨i, rfl⟩
        rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζ, one_pow, mul_one]
    · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i j hij
      have h1 : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_left_cancel₀ hu0 hij
      exact Fin.ext (hprim.pow_inj i.2 j.2 h1)
  · intro hd2 c hc
    have hf : fermatSlice d c = X ^ d := by
      simp [fermatSlice, hc]
    refine ⟨?_, ?_⟩
    · rw [hf]
      exact pow_ne_zero _ X_ne_zero
    · intro x
      rw [hf, eval_pow, eval_X]
      exact pow_eq_zero_iff (by omega)

end OMA.P_mo_470479

/-- The nodal cubic is parametrised by t = y/x; a point of B separating the finitely many homomorphisms exists because a vector space over an infinite field is not a finite union of proper subspaces, and its images are roots of one monic polynomial; the remaining clauses are the root bound and separability of split and Fermat polynomials. -/
theorem OMA.solution : type_of% @OMA.S_mo_470479.main :=
  ⟨fun K _ h2 => OMA.P_mo_470479.partA K h2,
   fun k A B Ω _ _ _ _ _ ι sB sΩ d hmb S h1 h2 =>
     OMA.P_mo_470479.partB k A B Ω ι sB sΩ d hmb S h1 h2,
   fun K _ _ d => OMA.P_mo_470479.partC K d,
   fun K _ _ d hd1 hdK => OMA.P_mo_470479.partD K d hd1 hdK⟩
