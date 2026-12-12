import OMAStatements.S_mo_14860
import Mathlib

namespace OMA.P_mo_14860

open OMA.S_mo_14860

instance instRing (A : AssocAlg) : Ring A.car :=
  @Ring.ofMinimalAxioms A.car ⟨A.add⟩ ⟨A.mul⟩ ⟨A.neg⟩ ⟨A.zero⟩ ⟨A.one⟩
    A.add_assoc A.zero_add (fun a => (A.add_comm _ _).trans (A.add_neg_cancel a))
    A.mul_assoc A.one_mul A.mul_one A.left_distrib A.right_distrib

theorem add_eq (A : AssocAlg) (x y : A.car) : A.add x y = x + y := rfl
theorem mul_eq (A : AssocAlg) (x y : A.car) : A.mul x y = x * y := rfl
theorem neg_eq (A : AssocAlg) (x : A.car) : A.neg x = -x := rfl
theorem zero_eq (A : AssocAlg) : A.zero = 0 := rfl
theorem one_eq (A : AssocAlg) : A.one = 1 := rfl
theorem sub_eq (A : AssocAlg) (x y : A.car) : A.sub x y = x - y := by
  rw [sub_eq_add_neg]; rfl

theorem der_ring {A : AssocAlg} {f : A.car → A.car} (hf : IsDer A f) :
    (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = x * f y + f x * y) := hf

theorem der_of {A : AssocAlg} {f : A.car → A.car}
    (fa : ∀ x y, f (x + y) = f x + f y) (fm : ∀ x y, f (x * y) = x * f y + f x * y) :
    IsDer A f := ⟨fa, fm⟩

theorem map_zero' {R : Type} [Ring R] {f : R → R} (fa : ∀ x y, f (x + y) = f x + f y) :
    f 0 = 0 :=
  add_left_cancel (a := f 0) (by rw [add_zero, ← fa, add_zero])

theorem map_neg' {R : Type} [Ring R] {f : R → R} (fa : ∀ x y, f (x + y) = f x + f y)
    (x : R) : f (-x) = -f x :=
  eq_neg_of_add_eq_zero_left (by rw [← fa, neg_add_cancel, map_zero' fa])

theorem map_sub' {R : Type} [Ring R] {f : R → R} (fa : ∀ x y, f (x + y) = f x + f y)
    (x y : R) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, fa, map_neg' fa, ← sub_eq_add_neg]

theorem part1 : part1_gerstenhaber := by
  intro A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x y
    simp only [delta1, delta0, add_eq, mul_eq, zero_eq, sub_eq]
    noncomm_ring
  · intro a
    refine der_of ?_ ?_
    · intro x y
      simp only [delta0, sub_eq, mul_eq]
      noncomm_ring
    · intro x y
      simp only [delta0, sub_eq, mul_eq]
      noncomm_ring
  · intro f g hf hg
    obtain ⟨fa, fm⟩ := der_ring hf
    obtain ⟨ga, gm⟩ := der_ring hg
    refine der_of ?_ ?_
    · intro x y
      simp only [gBracket11, sub_eq, fa, ga]
      abel
    · intro x y
      simp only [gBracket11, sub_eq, fa, ga, fm, gm]
      noncomm_ring
  · intro f x
    simp only [gBracket11, sub_eq, zero_eq, sub_self]
  · intro f g x
    simp only [gBracket11, sub_eq, neg_eq, neg_sub]
  · intro f g h x hf hg hh
    have fs := map_sub' (der_ring hf).1
    have gs := map_sub' (der_ring hg).1
    have hs := map_sub' (der_ring hh).1
    simp only [gBracket11, sub_eq, add_eq, zero_eq, fs, gs, hs]
    abel
  · intro f a hf x
    have fs := map_sub' (der_ring hf).1
    have fm := (der_ring hf).2
    simp only [gBracket11, gBracket10, delta0, sub_eq, mul_eq, fs, fm]
    abel
  · intro f a hf ha x
    have fm := (der_ring hf).2
    have ha' : ∀ y, a * y = y * a := ha
    show f a * x = x * f a
    have h1 := fm a x
    rw [ha' x, fm x a, ha' (f x), add_comm (x * f a)] at h1
    exact (add_left_cancel h1).symm
  · intro a f ha hf
    obtain ⟨fa, fm⟩ := der_ring hf
    have ha' : ∀ y, a * y = y * a := ha
    refine der_of ?_ ?_
    · intro x y
      show a * f (x + y) = a * f x + a * f y
      rw [fa, mul_add]
    · intro x y
      show a * f (x * y) = x * (a * f y) + a * f x * y
      rw [fm, mul_add, ← mul_assoc a x, ha' x]
      noncomm_ring
  · intro a b ha x
    have ha' : ∀ y, a * y = y * a := ha
    show a * (b * x - x * b) = a * b * x - x * (a * b)
    rw [show x * (a * b) = a * x * b by rw [← mul_assoc, ← ha' x]]
    noncomm_ring
  · intro f g a hf hg ha x
    have fm := (der_ring hf).2
    show f (a * g x) - a * g (f x) = f a * g x + a * (f (g x) - g (f x))
    rw [fm]
    noncomm_ring

/-! Matrix entry lemmas -/

theorem ext' {α : Type} (X Y : Mat2 α) (h1 : Mat2.m11 X = Mat2.m11 Y)
    (h2 : Mat2.m12 X = Mat2.m12 Y) (h3 : Mat2.m21 X = Mat2.m21 Y)
    (h4 : Mat2.m22 X = Mat2.m22 Y) : X = Y := by
  cases X; cases Y
  rw [Mat2.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

@[simp] theorem m11_mul (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m11 (X * Y) = Mat2.m11 X * Mat2.m11 Y + Mat2.m12 X * Mat2.m21 Y := rfl
@[simp] theorem m11_add (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m11 (X + Y) = Mat2.m11 X + Mat2.m11 Y := rfl
@[simp] theorem m11_sub (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m11 (X - Y) = Mat2.m11 X - Mat2.m11 Y := rfl
@[simp] theorem m11_neg (A : AssocAlg) (X : (mat2Of A).car) :
    Mat2.m11 (-X) = -Mat2.m11 X := rfl
@[simp] theorem m11_zero (A : AssocAlg) : Mat2.m11 (0 : (mat2Of A).car) = 0 := rfl
@[simp] theorem m11_one (A : AssocAlg) : Mat2.m11 (1 : (mat2Of A).car) = 1 := rfl
@[simp] theorem m11_phi0 (A : AssocAlg) (a : A.car) : Mat2.m11 (phi0 A a) = a := rfl
@[simp] theorem m11_phi1 (A : AssocAlg) (f : A.car → A.car) (X : (mat2Of A).car) :
    Mat2.m11 (phi1 A f X) = f (Mat2.m11 X) := rfl
@[simp] theorem m12_mul (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m12 (X * Y) = Mat2.m11 X * Mat2.m12 Y + Mat2.m12 X * Mat2.m22 Y := rfl
@[simp] theorem m12_add (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m12 (X + Y) = Mat2.m12 X + Mat2.m12 Y := rfl
@[simp] theorem m12_sub (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m12 (X - Y) = Mat2.m12 X - Mat2.m12 Y := rfl
@[simp] theorem m12_neg (A : AssocAlg) (X : (mat2Of A).car) :
    Mat2.m12 (-X) = -Mat2.m12 X := rfl
@[simp] theorem m12_zero (A : AssocAlg) : Mat2.m12 (0 : (mat2Of A).car) = 0 := rfl
@[simp] theorem m12_one (A : AssocAlg) : Mat2.m12 (1 : (mat2Of A).car) = 0 := rfl
@[simp] theorem m12_phi0 (A : AssocAlg) (a : A.car) : Mat2.m12 (phi0 A a) = 0 := rfl
@[simp] theorem m12_phi1 (A : AssocAlg) (f : A.car → A.car) (X : (mat2Of A).car) :
    Mat2.m12 (phi1 A f X) = f (Mat2.m12 X) := rfl
@[simp] theorem m21_mul (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m21 (X * Y) = Mat2.m21 X * Mat2.m11 Y + Mat2.m22 X * Mat2.m21 Y := rfl
@[simp] theorem m21_add (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m21 (X + Y) = Mat2.m21 X + Mat2.m21 Y := rfl
@[simp] theorem m21_sub (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m21 (X - Y) = Mat2.m21 X - Mat2.m21 Y := rfl
@[simp] theorem m21_neg (A : AssocAlg) (X : (mat2Of A).car) :
    Mat2.m21 (-X) = -Mat2.m21 X := rfl
@[simp] theorem m21_zero (A : AssocAlg) : Mat2.m21 (0 : (mat2Of A).car) = 0 := rfl
@[simp] theorem m21_one (A : AssocAlg) : Mat2.m21 (1 : (mat2Of A).car) = 0 := rfl
@[simp] theorem m21_phi0 (A : AssocAlg) (a : A.car) : Mat2.m21 (phi0 A a) = 0 := rfl
@[simp] theorem m21_phi1 (A : AssocAlg) (f : A.car → A.car) (X : (mat2Of A).car) :
    Mat2.m21 (phi1 A f X) = f (Mat2.m21 X) := rfl
@[simp] theorem m22_mul (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m22 (X * Y) = Mat2.m21 X * Mat2.m12 Y + Mat2.m22 X * Mat2.m22 Y := rfl
@[simp] theorem m22_add (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m22 (X + Y) = Mat2.m22 X + Mat2.m22 Y := rfl
@[simp] theorem m22_sub (A : AssocAlg) (X Y : (mat2Of A).car) :
    Mat2.m22 (X - Y) = Mat2.m22 X - Mat2.m22 Y := rfl
@[simp] theorem m22_neg (A : AssocAlg) (X : (mat2Of A).car) :
    Mat2.m22 (-X) = -Mat2.m22 X := rfl
@[simp] theorem m22_zero (A : AssocAlg) : Mat2.m22 (0 : (mat2Of A).car) = 0 := rfl
@[simp] theorem m22_one (A : AssocAlg) : Mat2.m22 (1 : (mat2Of A).car) = 1 := rfl
@[simp] theorem m22_phi0 (A : AssocAlg) (a : A.car) : Mat2.m22 (phi0 A a) = a := rfl
@[simp] theorem m22_phi1 (A : AssocAlg) (f : A.car → A.car) (X : (mat2Of A).car) :
    Mat2.m22 (phi1 A f X) = f (Mat2.m22 X) := rfl

def u11 (A : AssocAlg) : (mat2Of A).car := ⟨A.one, A.zero, A.zero, A.zero⟩
def u12 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.one, A.zero, A.zero⟩
def u21 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.one, A.zero⟩
def u22 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.zero, A.one⟩
def cEmb (A : AssocAlg) (a : A.car) : (mat2Of A).car := ⟨a, A.zero, A.zero, A.zero⟩

@[simp] theorem m11_u11 (A : AssocAlg) : Mat2.m11 (u11 A) = 1 := rfl
@[simp] theorem m12_u11 (A : AssocAlg) : Mat2.m12 (u11 A) = 0 := rfl
@[simp] theorem m21_u11 (A : AssocAlg) : Mat2.m21 (u11 A) = 0 := rfl
@[simp] theorem m22_u11 (A : AssocAlg) : Mat2.m22 (u11 A) = 0 := rfl
@[simp] theorem m11_u12 (A : AssocAlg) : Mat2.m11 (u12 A) = 0 := rfl
@[simp] theorem m12_u12 (A : AssocAlg) : Mat2.m12 (u12 A) = 1 := rfl
@[simp] theorem m21_u12 (A : AssocAlg) : Mat2.m21 (u12 A) = 0 := rfl
@[simp] theorem m22_u12 (A : AssocAlg) : Mat2.m22 (u12 A) = 0 := rfl
@[simp] theorem m11_u21 (A : AssocAlg) : Mat2.m11 (u21 A) = 0 := rfl
@[simp] theorem m12_u21 (A : AssocAlg) : Mat2.m12 (u21 A) = 0 := rfl
@[simp] theorem m21_u21 (A : AssocAlg) : Mat2.m21 (u21 A) = 1 := rfl
@[simp] theorem m22_u21 (A : AssocAlg) : Mat2.m22 (u21 A) = 0 := rfl
@[simp] theorem m11_u22 (A : AssocAlg) : Mat2.m11 (u22 A) = 0 := rfl
@[simp] theorem m12_u22 (A : AssocAlg) : Mat2.m12 (u22 A) = 0 := rfl
@[simp] theorem m21_u22 (A : AssocAlg) : Mat2.m21 (u22 A) = 0 := rfl
@[simp] theorem m22_u22 (A : AssocAlg) : Mat2.m22 (u22 A) = 1 := rfl
@[simp] theorem m11_cEmb (A : AssocAlg) (a : A.car) : Mat2.m11 (cEmb A a) = a := rfl
@[simp] theorem m12_cEmb (A : AssocAlg) (a : A.car) : Mat2.m12 (cEmb A a) = 0 := rfl
@[simp] theorem m21_cEmb (A : AssocAlg) (a : A.car) : Mat2.m21 (cEmb A a) = 0 := rfl
@[simp] theorem m22_cEmb (A : AssocAlg) (a : A.car) : Mat2.m22 (cEmb A a) = 0 := rfl

theorem u11_u11 (A : AssocAlg) : u11 A * u11 A = u11 A := by
  apply ext' <;> simp
theorem u11_u12 (A : AssocAlg) : u11 A * u12 A = u12 A := by
  apply ext' <;> simp
theorem u11_u21 (A : AssocAlg) : u11 A * u21 A = 0 := by
  apply ext' <;> simp
theorem u12_u11 (A : AssocAlg) : u12 A * u11 A = 0 := by
  apply ext' <;> simp
theorem u12_u12 (A : AssocAlg) : u12 A * u12 A = 0 := by
  apply ext' <;> simp
theorem u12_u21 (A : AssocAlg) : u12 A * u21 A = u11 A := by
  apply ext' <;> simp
theorem u21_u11 (A : AssocAlg) : u21 A * u11 A = u21 A := by
  apply ext' <;> simp
theorem u21_u21 (A : AssocAlg) : u21 A * u21 A = 0 := by
  apply ext' <;> simp
theorem u21_u12 (A : AssocAlg) : u21 A * u12 A = u22 A := by
  apply ext' <;> simp
theorem usum (A : AssocAlg) : u11 A + u22 A = 1 := by
  apply ext' <;> simp
theorem sand11 (A : AssocAlg) (Y : (mat2Of A).car) :
    u11 A * Y * u11 A = cEmb A (Mat2.m11 Y) := by
  apply ext' <;> simp
theorem sand12 (A : AssocAlg) (Y : (mat2Of A).car) :
    u11 A * Y * u21 A = cEmb A (Mat2.m12 Y) := by
  apply ext' <;> simp
theorem sand21 (A : AssocAlg) (Y : (mat2Of A).car) :
    u12 A * Y * u11 A = cEmb A (Mat2.m21 Y) := by
  apply ext' <;> simp
theorem sand22 (A : AssocAlg) (Y : (mat2Of A).car) :
    u12 A * Y * u21 A = cEmb A (Mat2.m22 Y) := by
  apply ext' <;> simp
theorem cEmb_add (A : AssocAlg) (a b : A.car) : cEmb A (a + b) = cEmb A a + cEmb A b := by
  apply ext' <;> simp
theorem cEmb_mul (A : AssocAlg) (a b : A.car) : cEmb A (a * b) = cEmb A a * cEmb A b := by
  apply ext' <;> simp
theorem cEmb_mul_m11 (A : AssocAlg) (a : A.car) (Y : (mat2Of A).car) :
    Mat2.m11 (cEmb A a * Y) = a * Mat2.m11 Y := by
  simp
theorem mul_cEmb_m11 (A : AssocAlg) (b : A.car) (Y : (mat2Of A).car) :
    Mat2.m11 (Y * cEmb A b) = Mat2.m11 Y * b := by
  simp

/-- A derivation of a ring with matrix units agrees with an inner derivation on the units. -/
theorem core {R : Type} [Ring R] (e11 e12 e21 e22 : R) (h1111 : e11 * e11 = e11)
    (h2112 : e21 * e12 = e22) (hsum : e11 + e22 = 1) (E : R → R)
    (fm : ∀ x y, E (x * y) = x * E y + E x * y) (u p q r s : R)
    (hp : e11 * u = p) (hq : e12 * u = q) (hr : u * e11 = r) (hs : u * e21 = s) :
    (E e11 * e11 + E e21 * e12) * u - u * (E e11 * e11 + E e21 * e12)
      = E u + (E e11 * p + E e21 * q - E r * e11 - E s * e12) := by
  have a1 : u * E e11 = E r - E u * e11 := by rw [← hr, fm, add_sub_cancel_right]
  have a2 : u * E e21 = E s - E u * e21 := by rw [← hs, fm, add_sub_cancel_right]
  have k : E u = E u * (e11 * e11) + E u * (e21 * e12) := by
    rw [h1111, h2112, ← mul_add, hsum, mul_one]
  calc (E e11 * e11 + E e21 * e12) * u - u * (E e11 * e11 + E e21 * e12)
      = E e11 * (e11 * u) + E e21 * (e12 * u) - (u * E e11) * e11 - (u * E e21) * e12 := by
        noncomm_ring
    _ = E e11 * p + E e21 * q - (E r - E u * e11) * e11 - (E s - E u * e21) * e12 := by
        rw [hp, hq, a1, a2]
    _ = (E u * (e11 * e11) + E u * (e21 * e12))
          + (E e11 * p + E e21 * q - E r * e11 - E s * e12) := by
        noncomm_ring
    _ = E u + (E e11 * p + E e21 * q - E r * e11 - E s * e12) := by rw [← k]

theorem phi1_der (A : AssocAlg) (f : A.car → A.car) (hf : IsDer A f) :
    IsDer (mat2Of A) (phi1 A f) := by
  obtain ⟨fa, fm⟩ := der_ring hf
  refine der_of ?_ ?_
  · intro X Y
    apply ext' <;> simp [fa]
  · intro X Y
    apply ext' <;> simp [fa, fm] <;> abel

theorem phi1_delta0 (A : AssocAlg) (a : A.car) (X : (mat2Of A).car) :
    phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X := by
  apply ext' <;> simp [delta0, sub_eq, mul_eq]

theorem inner_of (A : AssocAlg) (f : A.car → A.car)
    (h : IsInnerDer (mat2Of A) (phi1 A f)) : IsInnerDer A f := by
  obtain ⟨W, hW⟩ := h
  refine ⟨Mat2.m11 W, fun x => ?_⟩
  have h := congrArg Mat2.m11 (hW (cEmb A x))
  simpa [delta0, sub_eq, mul_eq] using h

theorem inner_to (A : AssocAlg) (f : A.car → A.car)
    (h : IsInnerDer A f) : IsInnerDer (mat2Of A) (phi1 A f) := by
  obtain ⟨a, ha⟩ := h
  have hf : f = delta0 A a := funext ha
  refine ⟨phi0 A a, fun X => ?_⟩
  rw [hf]
  exact phi1_delta0 A a X

theorem surj (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car) (hE : IsDer (mat2Of A) E) :
    ∃ D : A.car → A.car, ∃ W : (mat2Of A).car, IsDer A D ∧
      ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X := by
  obtain ⟨fa, fm⟩ := der_ring hE
  have E0 : E 0 = 0 := map_zero' fa
  obtain ⟨w, hw⟩ : ∃ w : (mat2Of A).car, w = E (u11 A) * u11 A + E (u21 A) * u12 A :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (mat2Of A).car → (mat2Of A).car,
      ∀ X, G X = E X - (w * X - X * w) := ⟨_, fun _ => rfl⟩
  have ga : ∀ x y, G (x + y) = G x + G y := by
    intro x y
    rw [hG, hG, hG, fa]
    noncomm_ring
  have gm : ∀ x y, G (x * y) = x * G y + G x * y := by
    intro x y
    rw [hG, hG, hG, fm]
    noncomm_ring
  have g11 : G (u11 A) = 0 := by
    rw [hG, hw, core (u11 A) (u12 A) (u21 A) (u22 A) (u11_u11 A) (u21_u12 A) (usum A) E fm
      (u11 A) (u11 A) 0 (u11 A) 0 (u11_u11 A) (u12_u11 A) (u11_u11 A) (u11_u21 A), E0]
    simp
  have g12 : G (u12 A) = 0 := by
    rw [hG, hw, core (u11 A) (u12 A) (u21 A) (u22 A) (u11_u11 A) (u21_u12 A) (usum A) E fm
      (u12 A) (u12 A) 0 0 (u11 A) (u11_u12 A) (u12_u12 A) (u12_u11 A) (u12_u21 A), E0]
    simp
  have g21 : G (u21 A) = 0 := by
    rw [hG, hw, core (u11 A) (u12 A) (u21 A) (u22 A) (u11_u11 A) (u21_u12 A) (usum A) E fm
      (u21 A) 0 (u11 A) (u21 A) 0 (u11_u21 A) (u12_u21 A) (u21_u11 A) (u21_u21 A), E0]
    simp
  have sw : ∀ l r X, G l = 0 → G r = 0 → G (l * X * r) = l * G X * r := by
    intro l r X hl hr
    rw [gm, gm, hl, hr, mul_zero, zero_mul, zero_add, add_zero]
  have key11 : ∀ X : (mat2Of A).car,
      Mat2.m11 (G (cEmb A (Mat2.m11 X))) = Mat2.m11 (G X) := by
    intro X
    calc Mat2.m11 (G (cEmb A (Mat2.m11 X)))
        = Mat2.m11 (G (u11 A * X * u11 A)) := by rw [sand11]
      _ = Mat2.m11 (u11 A * G X * u11 A) := by rw [sw _ _ _ g11 g11]
      _ = Mat2.m11 (cEmb A (Mat2.m11 (G X))) := by rw [sand11]
      _ = Mat2.m11 (G X) := rfl
  have key12 : ∀ X : (mat2Of A).car,
      Mat2.m11 (G (cEmb A (Mat2.m12 X))) = Mat2.m12 (G X) := by
    intro X
    calc Mat2.m11 (G (cEmb A (Mat2.m12 X)))
        = Mat2.m11 (G (u11 A * X * u21 A)) := by rw [sand12]
      _ = Mat2.m11 (u11 A * G X * u21 A) := by rw [sw _ _ _ g11 g21]
      _ = Mat2.m11 (cEmb A (Mat2.m12 (G X))) := by rw [sand12]
      _ = Mat2.m12 (G X) := rfl
  have key21 : ∀ X : (mat2Of A).car,
      Mat2.m11 (G (cEmb A (Mat2.m21 X))) = Mat2.m21 (G X) := by
    intro X
    calc Mat2.m11 (G (cEmb A (Mat2.m21 X)))
        = Mat2.m11 (G (u12 A * X * u11 A)) := by rw [sand21]
      _ = Mat2.m11 (u12 A * G X * u11 A) := by rw [sw _ _ _ g12 g11]
      _ = Mat2.m11 (cEmb A (Mat2.m21 (G X))) := by rw [sand21]
      _ = Mat2.m21 (G X) := rfl
  have key22 : ∀ X : (mat2Of A).car,
      Mat2.m11 (G (cEmb A (Mat2.m22 X))) = Mat2.m22 (G X) := by
    intro X
    calc Mat2.m11 (G (cEmb A (Mat2.m22 X)))
        = Mat2.m11 (G (u12 A * X * u21 A)) := by rw [sand22]
      _ = Mat2.m11 (u12 A * G X * u21 A) := by rw [sw _ _ _ g12 g21]
      _ = Mat2.m11 (cEmb A (Mat2.m22 (G X))) := by rw [sand22]
      _ = Mat2.m22 (G X) := rfl
  refine ⟨fun a => Mat2.m11 (G (cEmb A a)), w, der_of ?_ ?_, ?_⟩
  · intro x y
    show Mat2.m11 (G (cEmb A (x + y))) = Mat2.m11 (G (cEmb A x)) + Mat2.m11 (G (cEmb A y))
    rw [cEmb_add, ga, m11_add]
  · intro x y
    show Mat2.m11 (G (cEmb A (x * y)))
      = x * Mat2.m11 (G (cEmb A y)) + Mat2.m11 (G (cEmb A x)) * y
    rw [cEmb_mul, gm, m11_add, cEmb_mul_m11, mul_cEmb_m11]
  · intro X
    have hphi : phi1 A (fun a => Mat2.m11 (G (cEmb A a))) X = G X := by
      apply ext'
      · exact key11 X
      · exact key12 X
      · exact key21 X
      · exact key22 X
    show E X = phi1 A _ X + (w * X - X * w)
    rw [hphi, hG]
    abel

theorem part2 : part2_morita_invariance := by
  intro A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha X
    have ha' : ∀ x, a * x = x * a := ha
    apply ext' <;>
      simp [mul_eq, ha' (Mat2.m11 X), ha' (Mat2.m12 X), ha' (Mat2.m21 X), ha' (Mat2.m22 X)]
  · intro X hX x
    have h := congrArg Mat2.m11 (hX (phi0 A x))
    simpa [psi0, mul_eq] using h
  · intro a
    rfl
  · intro X hX
    have h1 := hX (u11 A)
    have h2 := hX (u12 A)
    have e12 : (0 : A.car) = Mat2.m12 X := by
      simpa [mul_eq] using congrArg Mat2.m12 h1
    have e21 : Mat2.m21 X = (0 : A.car) := by
      simpa [mul_eq] using congrArg Mat2.m21 h1
    have e22 : Mat2.m11 X = Mat2.m22 X := by
      simpa [mul_eq] using congrArg Mat2.m12 h2
    apply ext'
    · rfl
    · exact e12
    · exact e21.symm
    · exact e22
  · intro a b
    apply ext' <;> simp [mul_eq]
  · exact phi1_der A
  · exact phi1_delta0 A
  · intro f g X
    rfl
  · intro f a hf
    have f0 : f 0 = 0 := map_zero' (der_ring hf).1
    apply ext' <;> simp [gBracket10, f0]
  · intro a f X
    apply ext' <;> simp [gCup01, mul_eq]
  · intro f _
    exact ⟨inner_of A f, inner_to A f⟩
  · exact surj A

/-! Concrete witnesses -/

theorem dmul (p q : DualNum) :
    dualNumAlg.mul p q = (⟨p.a * q.a, p.a * q.b + p.b * q.a⟩ : DualNum) := rfl

theorem dn_comm (p q : DualNum) : dualNumAlg.mul p q = dualNumAlg.mul q p := by
  have h : (⟨p.a * q.a, p.a * q.b + p.b * q.a⟩ : DualNum)
      = ⟨q.a * p.a, q.a * p.b + q.b * p.a⟩ := by
    rw [DualNum.mk.injEq]
    constructor <;> ring
  exact h

theorem delta0_dn (a x : DualNum) : delta0 dualNumAlg a x = dualNumAlg.zero := by
  unfold delta0 AssocAlg.sub
  rw [dn_comm a x]
  exact dualNumAlg.add_neg_cancel _

theorem euler_der : IsDer dualNumAlg eulerDer := by
  constructor
  · intro x y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    rfl
  · intro x y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    show (⟨0, a * d + b * c⟩ : DualNum) = ⟨a * 0 + 0 * c, a * d + b * 0 + (0 * d + b * c)⟩
    rw [DualNum.mk.injEq]
    constructor <;> ring

theorem not_inner_euler : ¬ IsInnerDer dualNumAlg eulerDer := by
  rintro ⟨a, h⟩
  have h1 : eulerDer dualX = dualNumAlg.zero := (h dualX).trans (delta0_dn a dualX)
  have h2 := congrArg DualNum.b h1
  exact absurd h2 (by decide)

theorem part3 : part3_witnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => dn_comm dualX x
  · exact euler_der
  · exact not_inner_euler
  · exact phi1_der dualNumAlg eulerDer euler_der
  · exact fun h => not_inner_euler (inner_of dualNumAlg eulerDer h)
  · rfl
  · intro h
    have h2 := congrArg (fun X : (mat2Of dualNumAlg).car => DualNum.b (Mat2.m11 X)) h
    exact absurd h2 (by decide)
  · exact delta0_dn
  · exact ⟨dualE12, fun _ => rfl⟩
  · intro h
    have h2 := congrArg (fun X : (mat2Of dualNumAlg).car => DualNum.a (Mat2.m11 X)) h
    exact absurd h2 (by decide)

end OMA.P_mo_14860

/-- Turn each `AssocAlg` into a Mathlib ring, grind the Gerstenhaber identities with
`noncomm_ring`, and split any derivation of `M_2(A)` as an entrywise one plus the inner
derivation by `E(e11) e11 + E(e21) e12`. -/
theorem OMA.solution : type_of% @OMA.S_mo_14860.main :=
  ⟨OMA.P_mo_14860.part1, OMA.P_mo_14860.part2, OMA.P_mo_14860.part3⟩
