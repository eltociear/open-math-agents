import OMAStatements.S_mo_339290
import Mathlib

namespace OMA.Sol339290

open OMA.S_mo_339290

/-! The concrete witness: `ℤ[x, y]/(x^2, xy, y^2)` as triples. -/

abbrev T3 : AssocAlg where
  A := ℤ × ℤ × ℤ
  zero := (0, 0, 0)
  one := (1, 0, 0)
  add := fun x y => (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg := fun x => (-x.1, -x.2.1, -x.2.2)
  mul := fun x y => (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2 + x.2.2 * y.1)
  add_assoc := fun x y z =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  add_comm := fun x y =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  zero_add := fun x =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  add_neg := fun x =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  mul_assoc := fun x y z =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  one_mul := fun x =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  mul_one := fun x =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  left_distrib := fun x y z =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  right_distrib := fun x y z =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))

abbrev D1 : Cochain1 T3 where
  toFun := fun x => (0, 0, x.2.1)
  map_zero := rfl
  map_add := fun x y =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only))
  map_neg := fun x =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only))

abbrev D2 : Cochain1 T3 where
  toFun := fun x => (0, x.2.2, 0)
  map_zero := rfl
  map_add := fun x y =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only) (by dsimp only; ring))
  map_neg := fun x =>
    Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only) (by dsimp only; ring))

theorem part4 : ∃ (R : AssocAlg) (D₁ D₂ : Cochain1 R) (z : R.A),
    IsCocycle1 R D₁ ∧ IsCocycle1 R D₂ ∧
    (∃ x : R.A, gBracket11Fn R D₁ D₂ x ≠ R.zero) ∧
    (¬ ∃ a : R.A, ∀ x : R.A, gBracket11Fn R D₁ D₂ x = delta0Fn R a x) ∧
    IsCocycle0 R z ∧ D₁.toFun z ≠ R.zero := by
  refine ⟨T3, D1, D2, ((0, 1, 0) : ℤ × ℤ × ℤ), ?_, ?_, ⟨((0, 1, 0) : ℤ × ℤ × ℤ), ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [delta1Fn, AssocAlg.sub] <;> ring
  · intro x y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [delta1Fn, AssocAlg.sub] <;> ring
  · intro h
    have h2 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
    simp [gBracket11Fn, AssocAlg.sub] at h2
  · rintro ⟨a, h⟩
    have h2 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) (h ((0, 1, 0) : ℤ × ℤ × ℤ))
    simp [gBracket11Fn, delta0Fn, AssocAlg.sub] at h2
  · intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [delta0Fn, AssocAlg.sub] <;> ring
  · intro h
    have h2 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
    simp at h2

/-! The general theory, through a `Ring` instance on the carrier. -/

instance instAdd (R : AssocAlg) : Add R.A := ⟨R.add⟩
instance instMul (R : AssocAlg) : Mul R.A := ⟨R.mul⟩
instance instNeg (R : AssocAlg) : Neg R.A := ⟨R.neg⟩
instance instZero (R : AssocAlg) : Zero R.A := ⟨R.zero⟩
instance instOne (R : AssocAlg) : One R.A := ⟨R.one⟩

instance instRing (R : AssocAlg) : Ring R.A :=
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.one_mul R.mul_one R.left_distrib R.right_distrib

theorem hadd (R : AssocAlg) (x y : R.A) : R.add x y = x + y := rfl
theorem hmul (R : AssocAlg) (x y : R.A) : R.mul x y = x * y := rfl
theorem hneg (R : AssocAlg) (x : R.A) : R.neg x = -x := rfl
theorem hzero (R : AssocAlg) : R.zero = (0 : R.A) := rfl
theorem hone (R : AssocAlg) : R.one = (1 : R.A) := rfl
theorem hsub (R : AssocAlg) (x y : R.A) : R.sub x y = x - y := (sub_eq_add_neg x y).symm

theorem fadd {R : AssocAlg} (f : Cochain1 R) (x y : R.A) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem fneg {R : AssocAlg} (f : Cochain1 R) (x : R.A) :
    f.toFun (-x) = -f.toFun x := f.map_neg x
theorem fsub {R : AssocAlg} (f : Cochain1 R) (x y : R.A) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, fadd, fneg, ← sub_eq_add_neg]
theorem fzero {R : AssocAlg} (f : Cochain1 R) : f.toFun (0 : R.A) = 0 := f.map_zero

theorem madd_left {R : AssocAlg} (μ : Cochain2 R) (x₁ x₂ y : R.A) :
    μ.toFun (x₁ + x₂) y = μ.toFun x₁ y + μ.toFun x₂ y := μ.map_add_left x₁ x₂ y
theorem madd_right {R : AssocAlg} (μ : Cochain2 R) (x y₁ y₂ : R.A) :
    μ.toFun x (y₁ + y₂) = μ.toFun x y₁ + μ.toFun x y₂ := μ.map_add_right x y₁ y₂

theorem leib {R : AssocAlg} (f : Cochain1 R) (hf : IsCocycle1 R f) (x y : R.A) :
    f.toFun (x * y) = x * f.toFun y + f.toFun x * y := by
  have h := hf x y
  simp only [delta1Fn, hsub, hadd, hmul, hzero] at h
  calc f.toFun (x * y)
      = f.toFun (x * y) + (x * f.toFun y - f.toFun (x * y) + f.toFun x * y) := by
        rw [h, add_zero]
    _ = x * f.toFun y + f.toFun x * y := by abel

theorem central {R : AssocAlg} (z : R.A) (hz : IsCocycle0 R z) (x : R.A) : z * x = x * z := by
  have h := hz x
  simp only [delta0Fn, hsub, hmul, hzero] at h
  exact sub_eq_zero.mp h

theorem bimod_ext {R : AssocAlg} (φ ψ : BimodEnd R) (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

theorem bimod_one {R : AssocAlg} (φ : BimodEnd R) (x : R.A) :
    R.mul (φ.toFun R.one) x = φ.toFun x := by
  rw [← φ.map_right, R.one_mul]

theorem bimod_one' {R : AssocAlg} (φ : BimodEnd R) (x : R.A) :
    R.mul x (φ.toFun R.one) = φ.toFun x := by
  rw [← φ.map_left, R.mul_one]

def centerEquiv (R : AssocAlg) : BimodEnd R ≃ { z : R.A // IsCocycle0 R z } where
  toFun := fun φ => ⟨φ.toFun R.one, fun x => by
    unfold delta0Fn
    rw [bimod_one, bimod_one', hsub]
    exact sub_self _⟩
  invFun := fun z =>
    { toFun := fun x => R.mul z.val x
      map_left := fun a x => by
        have h := central z.val z.property a
        simp only [hmul]
        rw [← mul_assoc, h, mul_assoc]
      map_right := fun x b => (R.mul_assoc _ _ _).symm }
  left_inv := fun φ => bimod_ext _ _ (funext fun x => bimod_one φ x)
  right_inv := fun z => Subtype.ext (R.mul_one z.val)

theorem comp_comm {R : AssocAlg} (φ ψ : BimodEnd R) : compBimodEnd φ ψ = compBimodEnd ψ φ := by
  apply bimod_ext
  funext x
  change φ.toFun (ψ.toFun x) = ψ.toFun (φ.toFun x)
  calc φ.toFun (ψ.toFun x) = φ.toFun (R.mul (ψ.toFun R.one) x) := by rw [bimod_one]
    _ = R.mul (ψ.toFun R.one) (φ.toFun x) := φ.map_left _ _
    _ = ψ.toFun (φ.toFun x) := bimod_one ψ _

end OMA.Sol339290

open OMA.S_mo_339290 OMA.Sol339290 in
theorem OMA.solution : type_of% @OMA.S_mo_339290.main := by
  refine ⟨fun R => ⟨?_, ?_, ?_⟩, fun R => ⟨⟨centerEquiv R, fun _ => rfl, fun _ _ => rfl⟩, comp_comm⟩,
    fun R => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, part4⟩
  · intro a x y
    simp only [delta0Fn, hsub, hadd, hmul, hzero]
    noncomm_ring
  · intro f x y z
    simp only [delta1Fn, hsub, hadd, hmul, hzero, mul_assoc]
    noncomm_ring
  · intro f x y
    simp only [delta1Fn, gBracket12Fn, multCochain, hsub, hadd, hmul, hneg]
    noncomm_ring
  · intro f hf z hz x
    simp only [delta0Fn, hsub, hmul, hzero]
    have h1 := leib f hf z x
    have h2 := leib f hf x z
    rw [central z hz x] at h1
    have h3 : x * f.toFun z + f.toFun x * z = f.toFun x * z + f.toFun z * x := by
      rw [← h2, h1, central z hz (f.toFun x)]
    rw [add_comm (f.toFun x * z)] at h3
    rw [sub_eq_zero]
    exact (add_right_cancel h3).symm
  · intro a z hz
    simp only [delta0Fn, hsub, hmul, hzero]
    rw [sub_eq_zero]
    exact (central z hz a).symm
  · intro f g hf hg x y
    simp only [gBracket11Fn, hsub, hadd, hmul, hzero, leib f hf, leib g hg, fadd]
    noncomm_ring
  · intro f hf a x
    simp only [delta0Fn, hsub, hmul, fsub, leib f hf]
    noncomm_ring
  · intro f g x
    simp only [gBracket11Fn, hsub, hadd, hzero]
    abel
  · intro f g h x
    simp only [gBracket11Fn, hsub, hadd, hzero, fsub]
    abel
  · intro f hf μ hμ x y z
    have e1 := hμ x y z
    have e2 := hμ (f.toFun x) y z
    have e3 := hμ x (f.toFun y) z
    have e4 := hμ x y (f.toFun z)
    simp only [delta2Fn, hsub, hadd, hmul, hzero] at e1 e2 e3 e4
    have e1' := congrArg f.toFun e1
    simp only [fsub, fadd, leib f hf, fzero] at e1'
    have hc := congrArg₂ (fun a b : R.A => a - b)
      (congrArg₂ (fun a b : R.A => a - b) (congrArg₂ (fun a b : R.A => a - b) e1' e2) e3) e4
    simp only [sub_zero] at hc
    simp only [gBracket12Fn, hsub, hadd, hmul, hzero, leib f hf, madd_left, madd_right]
    refine Eq.trans ?_ hc
    noncomm_ring
  · intro f g hf x y
    simp only [delta1Fn, gBracket11Fn, hsub, hadd, hmul, fsub, fadd, leib f hf]
    noncomm_ring
