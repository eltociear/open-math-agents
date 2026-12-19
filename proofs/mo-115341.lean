import OMAStatements.S_mo_115341
import Mathlib

namespace OMA.P_mo_115341

open OMA.S_mo_115341

noncomputable instance fieldInst (E : QuadExt) : Field E.carrier :=
  letI : Add E.carrier := ⟨E.add⟩
  letI : Mul E.carrier := ⟨E.mul⟩
  letI : Neg E.carrier := ⟨E.neg⟩
  letI : Zero E.carrier := ⟨E.zero⟩
  letI : One E.carrier := ⟨E.one⟩
  letI : Inv E.carrier := ⟨fun x => @ite _ (x = E.zero) (Classical.propDecidable _) E.zero (E.inv x)⟩
  Field.ofMinimalAxioms E.carrier E.add_assoc E.zero_add
    (fun a => by
      change E.add (E.neg a) a = E.zero
      rw [E.add_comm]; exact E.add_neg a)
    E.mul_assoc E.mul_comm E.one_mul
    (fun a ha => by
      change E.mul a (@ite _ (a = E.zero) (Classical.propDecidable _) E.zero (E.inv a)) = E.one
      rw [if_neg (show ¬ a = E.zero from ha)]; exact E.mul_inv a ha)
    (by
      change @ite _ (E.zero = E.zero) (Classical.propDecidable _) E.zero (E.inv E.zero) = E.zero
      rw [if_pos rfl])
    E.left_distrib ⟨_, _, E.zero_ne_one⟩

instance groupInst (W : WeilQuadGroup) : Group W.carrier :=
  letI : Mul W.carrier := ⟨W.mul⟩
  letI : One W.carrier := ⟨W.one⟩
  letI : Inv W.carrier := ⟨W.inv⟩
  Group.ofRightAxioms W.mul_assoc W.mul_one W.mul_inv

instance commGroupInst (C : MultAbGrp) : CommGroup C.carrier :=
  letI : Mul C.carrier := ⟨C.mul⟩
  letI : One C.carrier := ⟨C.one⟩
  letI : Inv C.carrier := ⟨C.inv⟩
  { Group.ofRightAxioms C.mul_assoc (fun a => by
      change C.mul a C.one = a
      rw [C.mul_comm]; exact C.one_mul a) C.mul_inv with
    mul_comm := C.mul_comm }

section
variable {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp}

theorem cocyc (a : Cocycle1 W C) (x y : W.carrier) :
    a.toFun (x * y) = a.toFun x * (if W.sgn x then (a.toFun y)⁻¹ else a.toFun y) :=
  a.cocycle x y

theorem a_one (a : Cocycle1 W C) : a.toFun 1 = 1 := by
  have h := cocyc a 1 1
  rw [show W.sgn 1 = false from W.sgn_one, one_mul] at h
  simpa using h

theorem a_even (a : Cocycle1 W C) (x y : W.carrier) (hx : W.sgn x = false) :
    a.toFun (x * y) = a.toFun x * a.toFun y := by
  rw [cocyc, hx]; rfl

theorem a_odd (a : Cocycle1 W C) (x y : W.carrier) (hx : W.sgn x = true) :
    a.toFun (x * y) = a.toFun x * (a.toFun y)⁻¹ := by
  rw [cocyc, hx]; rfl

theorem a_conj (a : Cocycle1 W C) (x : W.carrier) (hx : W.sgn x = false) :
    a.toFun (W.wSigma * x * W.wSigma⁻¹) = (a.toFun x)⁻¹ := by
  have hs : W.sgn W.wSigma = true := W.sgn_wSigma
  have h1 := a_odd a W.wSigma W.wSigma⁻¹ hs
  rw [mul_inv_cancel, a_one] at h1
  have hinv : a.toFun W.wSigma⁻¹ = a.toFun W.wSigma := by
    have := h1.symm
    rw [mul_inv_eq_one] at this
    exact this.symm
  have hsx : W.sgn (W.wSigma * x) = true := by
    rw [show W.sgn (W.wSigma * x) = xor (W.sgn W.wSigma) (W.sgn x) from W.sgn_mul _ _, hs, hx]; rfl
  rw [a_odd a _ _ hsx, a_odd a _ _ hs, hinv]
  rw [mul_comm (a.toFun W.wSigma) _, mul_assoc, mul_inv_cancel, mul_one]

theorem sigma_zero (E : QuadExt) : E.sigma 0 = 0 := by
  have h := E.sigma_add 0 0
  change E.sigma (0 + 0) = E.sigma 0 + E.sigma 0 at h
  rw [zero_add] at h
  linear_combination -h

theorem sigma_ne (E : QuadExt) (y : E.carrier) (hy : y ≠ 0) : E.sigma y ≠ 0 := by
  intro h
  apply hy
  rw [← E.sigma_invol y, h, sigma_zero]

theorem sigma_mul' (E : QuadExt) (x y : E.carrier) : E.sigma (x * y) = E.sigma x * E.sigma y :=
  E.sigma_mul x y

theorem sigma_add' (E : QuadExt) (x y : E.carrier) : E.sigma (x + y) = E.sigma x + E.sigma y :=
  E.sigma_add x y

theorem sigma_neg' (E : QuadExt) (x : E.carrier) : E.sigma (-x) = -E.sigma x :=
  E.sigma_neg x

theorem sigma_one' (E : QuadExt) : E.sigma 1 = 1 := E.sigma_one

theorem sigma_inv' (E : QuadExt) (x : E.carrier) (hx : x ≠ 0) : E.sigma x⁻¹ = (E.sigma x)⁻¹ := by
  have h := sigma_mul' E x x⁻¹
  rw [mul_inv_cancel₀ hx, sigma_one'] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem kill (A : Reciprocity E W) (a : Cocycle1 W C) (f : E.carrier) (hf : f ≠ 0)
    (hfix : E.sigma f = f) : a.toFun (A.art f) = 1 := by
  have art_mul : ∀ x y : E.carrier, x ≠ 0 → y ≠ 0 → A.art (x * y) = A.art x * A.art y :=
    fun x y hx hy => A.prod x y hx hy
  have hN : ∀ y : E.carrier, y ≠ 0 → a.toFun (A.art (y * E.sigma y)) = 1 := by
    intro y hy
    rw [art_mul y _ hy (sigma_ne E y hy), a_even a _ _ (A.even y hy)]
    rw [show A.art (E.sigma y) = W.wSigma * A.art y * W.wSigma⁻¹ from A.conj y hy,
      a_conj a _ (A.even y hy), mul_inv_cancel]
  obtain ⟨y, hy, h | h⟩ := A.cosets f hf hfix
  · rw [show f = y * E.sigma y from h]; exact hN y hy
  · rw [show f = A.c * (y * E.sigma y) from h]
    have hyN : y * E.sigma y ≠ 0 := mul_ne_zero hy (sigma_ne E y hy)
    rw [art_mul _ _ A.hc hyN, a_even a _ _ (A.even _ A.hc), hN y hy,
      show A.art A.c = W.wSigma * W.wSigma from A.square, a_odd a _ _ W.sgn_wSigma,
      mul_inv_cancel, mul_one]

theorem lift_eq (t : E.carrier) :
    liftUnit E t = @ite _ (t = -1) (E.decEq t (-1)) E.delta (1 + t) := rfl

theorem lift_prop (t : E.carrier) (ht : t * E.sigma t = 1) :
    liftUnit E t ≠ 0 ∧ t * E.sigma (liftUnit E t) = liftUnit E t := by
  rw [lift_eq]
  split_ifs with h
  · refine ⟨E.delta_ne_zero, ?_⟩
    rw [show E.sigma E.delta = -E.delta from E.sigma_delta, h]; ring
  · refine ⟨fun h0 => h (by linear_combination h0), ?_⟩
    rw [sigma_add', sigma_one']
    linear_combination ht

theorem part1 (A : Reciprocity E W) (a : Cocycle1 W C) (t : E.carrier)
    (ht : t * E.sigma t = 1) (u : E.carrier) (hu : u ≠ 0) (htu : t * E.sigma u = u) :
    a.toFun (A.art (liftUnit E t)) = a.toFun (A.art u) := by
  obtain ⟨hl0, hl⟩ := lift_prop t ht
  set l := liftUnit E t
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hsu : E.sigma u ≠ 0 := sigma_ne E u hu
  set f := l * u⁻¹ with hfdef
  have hf0 : f ≠ 0 := mul_ne_zero hl0 (inv_ne_zero hu)
  have hfix : E.sigma f = f := by
    rw [hfdef, sigma_mul', sigma_inv' E u hu]
    have e1 : E.sigma l = l / t := by field_simp; linear_combination hl
    have e2 : E.sigma u = u / t := by field_simp; linear_combination htu
    rw [e1, e2]; field_simp
  have hl' : l = f * u := by rw [hfdef]; field_simp
  rw [hl', show A.art (f * u) = A.art f * A.art u from A.prod f u hf0 hu,
    a_even a _ _ (A.even f hf0), kill A a f hf0 hfix, one_mul]

end

end OMA.P_mo_115341

open OMA.S_mo_115341 OMA.P_mo_115341 in
/-- Build a field on E; ℓ(t)/u lies in F, and the cocycle kills art(Fˣ) (norms and c), giving
independence of the lift, multiplicativity via u = ℓ(s)ℓ(t), and coboundaries vanish on even elements. -/
theorem OMA.solution : type_of% @OMA.S_mo_115341.main := by
  intro E W C A a
  have P1 : ∀ t, InAnisoTorus E t →
      ∀ u, u ≠ E.zero → E.mul t (E.sigma u) = u → value A a t = a.toFun (A.art u) :=
    fun t ht u hu htu => part1 A a t ht u hu htu
  refine ⟨P1, ?_, ?_⟩
  · intro s t hs ht
    have hs' : s * E.sigma s = 1 := hs
    have ht' : t * E.sigma t = 1 := ht
    obtain ⟨ls0, ls⟩ := lift_prop s hs'
    obtain ⟨lt0, lt⟩ := lift_prop t ht'
    have hst : InAnisoTorus E (E.mul s t) := by
      change (s * t) * E.sigma (s * t) = 1
      rw [sigma_mul']; linear_combination (t * E.sigma t) * hs' + ht'
    rw [P1 _ hst (liftUnit E s * liftUnit E t) (mul_ne_zero ls0 lt0) (by
      change (s * t) * E.sigma (liftUnit E s * liftUnit E t) = liftUnit E s * liftUnit E t
      rw [sigma_mul']; linear_combination (t * E.sigma (liftUnit E t)) * ls + liftUnit E s * lt)]
    rw [show A.art (liftUnit E s * liftUnit E t) = A.art (liftUnit E s) * A.art (liftUnit E t)
      from A.prod _ _ ls0 lt0, a_even a _ _ (A.even _ ls0)]
    rfl
  · intro b ⟨z, hz⟩ t ht
    obtain ⟨l0, _⟩ := lift_prop t (show t * E.sigma t = 1 from ht)
    unfold value
    rw [hz]
    unfold galActTorus
    rw [A.even _ l0]
    change b.toFun _ * (z * z⁻¹) = _
    rw [mul_inv_cancel, mul_one]
