import OMAStatements.S_mo_83329
import Mathlib

namespace OMA.P_mo_83329
open OMA.S_mo_83329

lemma bij_iff {R : Type*} [CommRing R] {g : ℕ} (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔ IsUnit A.det := by
  unfold hwLinearMap
  constructor
  · intro h
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    exact h.2
  · intro h
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr h
    exact ⟨Matrix.mulVec_injective_of_isUnit hA, Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩

lemma det_spec {R S : Type*} [CommRing R] [CommRing S] {g : ℕ} (s : R →+* S)
    (A : Matrix (Fin g) (Fin g) R) : (hwSpec s A).det = s A.det := by
  rw [RingHom.map_det]
  rfl

lemma det_mat1 {R : Type*} [CommRing R] (a : R) : (hwMat1 a).det = a := by
  rw [Matrix.det_unique]
  rfl

lemma frob_eq {R : Type*} [CommRing R] (p : ℕ) {g : ℕ} (A : Matrix (Fin g) (Fin g) R) :
    hwFrobOp p A = hwLinearMap A ∘ (fun v : Fin g → R => fun j => v j ^ p) := rfl

lemma pow_inj {κ : Type*} [Field κ] (p : ℕ) [Fact (Nat.Prime p)] [CharP κ p] (g : ℕ) :
    Function.Injective (fun v : Fin g → κ => fun j => v j ^ p) := by
  intro v w h
  funext j
  have := congrFun h j
  exact (frobenius_inj κ p) this

end OMA.P_mo_83329

open OMA.S_mo_83329 OMA.P_mo_83329 in
/-- Bijectivity of `v ↦ A v` is equivalent to `det A` being a unit, which is tested on residue fields;
Frobenius is injective on fields (bijective when perfect); the char-3 identity is a linear combination
of the curve equation and `x * xinv = 1`; the specializations come from `IsLocalization.Away.lift`. -/
theorem OMA.solution : type_of% @OMA.S_mo_83329.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _ R _ _ g A
    refine ⟨fun v w => ?_, fun r v => ?_, bij_iff A, ?_, ?_⟩
    · simp only [hwFrobOp]
      rw [← Matrix.mulVec_add]
      congr 1
      funext j
      simp [add_pow_char]
    · simp only [hwFrobOp]
      rw [← Matrix.mulVec_smul]
      congr 1
      funext j
      simp [mul_pow]
    · rw [bij_iff]
      constructor
      · intro h m _
        rw [bij_iff, det_spec]
        exact h.map _
      · intro h
        by_contra hu
        obtain ⟨m, hm, hdm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hu)
        have := h m
        rw [bij_iff, det_spec, Ideal.Quotient.eq_zero_iff_mem.mpr hdm] at this
        exact not_isUnit_zero this
    · rw [bij_iff]
      constructor
      · intro h κ _ s
        unfold IsFiberOrdinary
        rw [bij_iff, det_spec]
        exact h.map _
      · intro h
        by_contra hu
        obtain ⟨m, hm, hdm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hu)
        letI := Ideal.Quotient.field m
        have := h (R ⧸ m) (Ideal.Quotient.mk m)
        unfold IsFiberOrdinary at this
        rw [bij_iff, det_spec, Ideal.Quotient.eq_zero_iff_mem.mpr hdm] at this
        exact not_isUnit_zero this
  · intro p _ κ _ _ g A
    have hinj : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A) := by
      constructor
      · exact fun h => h.1
      · intro h
        rw [bij_iff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
        exact h
    refine ⟨by rw [bij_iff, isUnit_iff_ne_zero], hinj, fun h => ?_, fun hperf => ?_⟩
    · rw [frob_eq]
      exact h.1.comp (pow_inj p g)
    · have hpb : Function.Bijective (fun v : Fin g → κ => fun j => v j ^ p) := by
        refine ⟨pow_inj p g, fun w => ?_⟩
        choose d hd using hperf
        exact ⟨fun j => d (w j), funext fun j => hd (w j)⟩
      have e1 : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwFrobOp p A) := by
        rw [hinj, frob_eq]
        constructor
        · intro h; exact h.comp hpb.1
        · intro h
          intro a b hab
          obtain ⟨a', rfl⟩ := hpb.2 a
          obtain ⟨b', rfl⟩ := hpb.2 b
          have : a' = b' := h hab
          rw [this]
      have e2 : Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A) := by
        constructor
        · intro h; rw [frob_eq]; exact h.comp hpb
        · intro h; exact e1.mpr h.1
      refine ⟨e1, e2, ?_⟩
      constructor
      · intro h m
        exact (e2.mp h).iterate m
      · intro h
        exact e2.mpr (by simpa using h 1)
  · intro p _ R _ _
    refine ⟨?_, fun v => ?_⟩
    · rw [bij_iff, det_mat1]; exact isUnit_one
    · funext i
      rw [Subsingleton.elim i 0]
      simp [hwFrobOp, hwMat1, Matrix.mulVec, dotProduct]
  · intro R _ _ a b c x y xinv hE hx
    linear_combination (y * xinv ^ 3) * hE +
      (y * ((x * xinv) ^ 2 + x * xinv + 1) + a * y * xinv * (x * xinv + 1) + b * y * xinv ^ 2) * hx
  · have hs : paramSmooth ^ 2 + 1 = algebraMap (Polynomial (ZMod 3)) SmoothBaseF3
        (Polynomial.X ^ 2 + 1) := by
      simp [paramSmooth]
    have hsu : IsUnit (paramSmooth ^ 2 + 1) := by
      rw [hs]; exact IsLocalization.Away.algebraMap_isUnit _
    have spec : ∀ c : ZMod 3, IsUnit (c ^ 2 + 1) → ∃ s : SmoothBaseF3 →+* ZMod 3, s paramSmooth = c := by
      intro c hc
      have hg : IsUnit ((Polynomial.evalRingHom c) (Polynomial.X ^ 2 + 1)) := by simpa using hc
      refine ⟨IsLocalization.Away.lift (Polynomial.X ^ 2 + 1) hg, ?_⟩
      rw [paramSmooth, IsLocalization.Away.lift_eq]
      simp
    obtain ⟨s₀, hs₀⟩ := spec 0 (by decide)
    obtain ⟨s₁, hs₁⟩ := spec 1 (by decide)
    have ho : paramOrdinary * (paramOrdinary ^ 2 + 1) = algebraMap (Polynomial (ZMod 3)) OrdinaryBaseF3
        (Polynomial.X * (Polynomial.X ^ 2 + 1)) := by
      simp [paramOrdinary]
    have hou : IsUnit (paramOrdinary * (paramOrdinary ^ 2 + 1)) := by
      rw [ho]; exact IsLocalization.Away.algebraMap_isUnit _
    refine ⟨hsu, ⟨s₀, hs₀, ?_⟩, ⟨s₁, hs₁, ?_⟩, ?_, isUnit_of_mul_isUnit_right hou, ?_⟩
    · unfold IsFiberOrdinary
      rw [bij_iff, det_spec, det_mat1, hs₀]
      exact not_isUnit_zero
    · unfold IsFiberOrdinary
      rw [bij_iff, det_spec, det_mat1, hs₁]
      exact isUnit_one
    · rw [bij_iff, det_mat1]
      intro h
      have := h.map s₀
      rw [hs₀] at this
      exact not_isUnit_zero this
    · rw [bij_iff, det_mat1]
      exact isUnit_of_mul_isUnit_left hou
