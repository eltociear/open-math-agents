import OMAStatements.S_mo_132502
import Mathlib

namespace OMA.P_mo_132502
open OMA.S_mo_132502

section raw
variable (K : BaseField)

theorem add_zero' (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem cancel_self (x : K.carrier) (h : x = K.add x x) : x = K.zero := by
  have := congrArg (K.add (K.neg x)) h
  rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at this
  exact this.symm

theorem mul_zero' (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply cancel_self
  calc K.mul a K.zero = K.mul a (K.add K.zero K.zero) := by rw [K.zero_add]
    _ = _ := K.left_distrib _ _ _

theorem zero_mul' (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact mul_zero' K a

end raw

instance instZero (K : BaseField) : Zero K.carrier := ⟨K.zero⟩
instance instOne (K : BaseField) : One K.carrier := ⟨K.one⟩
instance instAdd (K : BaseField) : Add K.carrier := ⟨K.add⟩
instance instNeg (K : BaseField) : Neg K.carrier := ⟨K.neg⟩
instance instMul (K : BaseField) : Mul K.carrier := ⟨K.mul⟩

noncomputable instance instField (K : BaseField) : Field K.carrier where
  inv a := @ite _ (a = K.zero) (Classical.propDecidable _) K.zero (K.inv a)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := add_zero' K
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := K.add_left_neg
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one a := by
    show K.mul a K.one = a
    rw [K.mul_comm]; exact K.one_mul a
  zero_mul := zero_mul' K
  mul_zero := mul_zero' K
  left_distrib := K.left_distrib
  right_distrib a b c := by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c, K.mul_comm c]
  mul_comm := K.mul_comm
  exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
  mul_inv_cancel a ha := by
    show K.mul a (@ite _ (a = K.zero) (Classical.propDecidable _) K.zero (K.inv a)) = K.one
    rw [if_neg (show ¬ a = K.zero from ha)]; exact K.mul_inv_cancel a ha
  inv_zero := if_pos rfl
  nnqsmul := _
  qsmul := _

section
variable {K : BaseField}

@[simp] theorem add_eq (a b : K.carrier) : K.add a b = a + b := rfl
@[simp] theorem mul_eq (a b : K.carrier) : K.mul a b = a * b := rfl
@[simp] theorem neg_eq (a : K.carrier) : K.neg a = -a := rfl
@[simp] theorem zero_eq : K.zero = 0 := rfl
@[simp] theorem one_eq : K.one = 1 := rfl
@[simp] theorem sub_eq (a b : K.carrier) : sub K a b = a - b := (sub_eq_add_neg a b).symm

theorem him : K.im * K.im = -1 := K.im_sq
theorem two_ne : (2 : K.carrier) ≠ 0 := by
  rw [← one_add_one_eq_two]; exact K.two_ne_zero
theorem im_ne : K.im ≠ 0 := by
  intro h; have := @him K; rw [h, zero_mul] at this
  have h2 : (1 : K.carrier) = 0 := by linear_combination this
  exact one_ne_zero h2

theorem projEq_equiv : Equivalence (ProjEq K) where
  refl p := by show p.s0 * p.s1 = p.s1 * p.s0; ring
  symm {p q} h := by
    change p.s0 * q.s1 = p.s1 * q.s0 at h; show q.s0 * p.s1 = q.s1 * p.s0; linear_combination -h
  trans {a b c} h1 h2 := by
    change a.s0 * b.s1 = a.s1 * b.s0 at h1; change b.s0 * c.s1 = b.s1 * c.s0 at h2
    show a.s0 * c.s1 = a.s1 * c.s0
    rcases b.nonzero with hb | hb
    · have : b.s0 * (a.s0 * c.s1 - a.s1 * c.s0) = 0 := by
        linear_combination a.s0 * h2 + c.s0 * h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · exact sub_eq_zero.mp h
    · have : b.s1 * (a.s0 * c.s1 - a.s1 * c.s0) = 0 := by
        linear_combination c.s1 * h1 + a.s1 * h2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · exact sub_eq_zero.mp h

theorem mk_eq_iff (p q : HomPair K) :
    Quot.mk (ProjEq K) p = Quot.mk (ProjEq K) q ↔ p.s0 * q.s1 = p.s1 * q.s0 :=
  ⟨fun h => projEq_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem rel_transfer {p q : HomPair K} (h : p.s0 * q.s1 = p.s1 * q.s0) {a b : K.carrier}
    (hp : p.s0 * a = p.s1 * b) : q.s0 * a = q.s1 * b := by
  rcases p.nonzero with h0 | h1
  · apply mul_left_cancel₀ h0; linear_combination q.s0 * hp - b * h
  · apply mul_left_cancel₀ h1; linear_combination -a * h + q.s1 * hp

theorem projRel_mk (p : HomPair K) (a b : K.carrier) :
    projRel K (Quot.mk _ p) a b ↔ p.s0 * a = p.s1 * b :=
  ⟨fun ⟨q, hq, h⟩ => rel_transfer ((mk_eq_iff q p).1 hq) h, fun h => ⟨p, rfl, h⟩⟩

theorem projEq_of_rel {p q : HomPair K} {a b : K.carrier} (hab : a ≠ 0 ∨ b ≠ 0)
    (hp : p.s0 * a = p.s1 * b) (hq : q.s0 * a = q.s1 * b) : p.s0 * q.s1 = p.s1 * q.s0 := by
  rcases hab with ha | hb
  · have : (p.s0 * q.s1 - p.s1 * q.s0) * a = 0 := by linear_combination q.s1 * hp - p.s1 * hq
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h ha
  · have : (p.s0 * q.s1 - p.s1 * q.s0) * b = 0 := by linear_combination q.s0 * hp - p.s0 * hq
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hb

noncomputable def ratio : Proj1 K → K.carrier :=
  Quot.lift (fun p : HomPair K => p.s1 / p.s0) (fun p q h => by
    change p.s0 * q.s1 = p.s1 * q.s0 at h
    show p.s1 / p.s0 = q.s1 / q.s0
    by_cases hp : p.s0 = 0
    · have hp1 : p.s1 ≠ 0 := by have := p.nonzero; simpa [hp] using this
      have : q.s0 = 0 := by
        rw [hp, zero_mul] at h
        rcases mul_eq_zero.mp h.symm with h' | h'
        · exact absurd h' hp1
        · exact h'
      simp [hp, this]
    · have hq : q.s0 ≠ 0 := by
        intro hq; rw [hq, mul_zero] at h
        rcases mul_eq_zero.mp h with h' | h'
        · exact hp h'
        · have := q.nonzero; simp [hq, h'] at this
      rw [div_eq_div_iff hp hq]; linear_combination -h)

noncomputable def iratio : Proj1 K → K.carrier :=
  Quot.lift (fun p : HomPair K => p.s0 / p.s1) (fun p q h => by
    change p.s0 * q.s1 = p.s1 * q.s0 at h
    show p.s0 / p.s1 = q.s0 / q.s1
    by_cases hp : p.s1 = 0
    · have hp1 : p.s0 ≠ 0 := by have := p.nonzero; simpa [hp] using this
      have : q.s1 = 0 := by
        rw [hp, zero_mul] at h
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hp1
        · exact h'
      simp [hp, this]
    · have hq : q.s1 ≠ 0 := by
        intro hq; rw [hq, mul_zero] at h
        rcases mul_eq_zero.mp h.symm with h' | h'
        · exact hp h'
        · have := q.nonzero; simp [hq, h'] at this
      rw [div_eq_div_iff hp hq]; linear_combination h)

variable {X : Type} {B C : X → K.carrier}

theorem cover (q : TotalPt K B C) :
    q.w * q.w = q.t * B q.base - C q.base * C q.base := by
  have := q.eq_cover; simpa using this

theorem totalPt_ext {q q' : TotalPt K B C} (h1 : q.base = q'.base) (h2 : q.t = q'.t)
    (h3 : q.w = q'.w) : q = q' := by
  cases q; cases q'; cases h1; cases h2; cases h3; rfl

theorem smallRes_ext {r r' : SmallResPt K B C} (h1 : r.pt = r'.pt) (h2 : r.proj = r'.proj) :
    r = r' := by
  cases r; cases r'; cases h1; cases h2; rfl

theorem flopRes_ext {r r' : FlopResPt K B C} (h1 : r.pt = r'.pt) (h2 : r.proj = r'.proj) :
    r = r' := by
  cases r; cases r'; cases h1; cases h2; rfl

theorem blowUp_ext {r r' : BlowUpPt K B C} (h1 : r.base = r'.base) (h2 : r.proj = r'.proj) :
    r = r' := by
  cases r; cases r'; cases h1; cases h2; rfl


theorem c_zero {w c : K.carrier} (hu : w + K.im * c = 0) (hv : w - K.im * c = 0) :
    c = 0 ∧ w = 0 := by
  have h1 : (2 * K.im) * c = 0 := by linear_combination hu - hv
  have h2 : 2 * w = 0 := by linear_combination hu + hv
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (mul_ne_zero two_ne im_ne)
    · exact h
  · rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h two_ne
    · exact h

theorem projRel_zero (ρ : Proj1 K) {a b : K.carrier} (ha : a = 0) (hb : b = 0) :
    projRel K ρ a b := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep ρ
  rw [projRel_mk, ha, hb]; ring

theorem uv (q : TotalPt K B C) :
    (q.w + K.im * C q.base) * (q.w - K.im * C q.base) = q.t * B q.base := by
  linear_combination cover q - (C q.base * C q.base) * him

/-- scaling of the second homogeneous coordinate -/
def scalePair (k : K.carrier) (hk : k ≠ 0) (p : HomPair K) : HomPair K :=
  ⟨p.s0, k * p.s1, by
    rcases p.nonzero with h | h
    · exact Or.inl h
    · exact Or.inr (mul_ne_zero hk h)⟩

def scaleP (k : K.carrier) (hk : k ≠ 0) : Proj1 K → Proj1 K :=
  Quot.map (scalePair k hk) (fun p q h => by
    change p.s0 * q.s1 = p.s1 * q.s0 at h
    show p.s0 * (k * q.s1) = (k * p.s1) * q.s0
    linear_combination k * h)

theorem scaleP_scaleP (k k' : K.carrier) (hk : k ≠ 0) (hk' : k' ≠ 0) (h : k' * k = 1)
    (ρ : Proj1 K) : scaleP k' hk' (scaleP k hk ρ) = ρ := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep ρ
  show Quot.mk _ (scalePair k' hk' (scalePair k hk p)) = Quot.mk _ p
  rw [mk_eq_iff]
  show p.s0 * p.s1 = (k' * (k * p.s1)) * p.s0
  linear_combination (- p.s1 * p.s0) * h

theorem projRel_scale (k : K.carrier) (hk : k ≠ 0) (ρ : Proj1 K) (a c : K.carrier) :
    projRel K (scaleP k hk ρ) a c ↔ projRel K ρ a (k * c) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep ρ
  show projRel K (Quot.mk _ (scalePair k hk p)) a c ↔ _
  rw [projRel_mk, projRel_mk]
  show p.s0 * a = (k * p.s1) * c ↔ p.s0 * a = p.s1 * (k * c)
  constructor <;> intro h <;> linear_combination h

theorem kne : (-2 * K.im) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne) im_ne
theorem kne' : (K.im / 2) ≠ 0 := div_ne_zero im_ne two_ne
theorem lne : (2 * K.im) ≠ 0 := mul_ne_zero two_ne im_ne
theorem lne' : (-K.im / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr im_ne) two_ne
theorem kk1 : (K.im / 2) * (-2 * K.im) = 1 := by
  field_simp [two_ne]; linear_combination (-1:K.carrier) * him
theorem kk2 : (-2 * K.im) * (K.im / 2) = 1 := by rw [mul_comm]; exact kk1
theorem ll1 : (-K.im / 2) * (2 * K.im) = 1 := by
  field_simp [two_ne]; linear_combination (-1:K.carrier) * him
theorem ll2 : (2 * K.im) * (-K.im / 2) = 1 := by rw [mul_comm]; exact ll1

theorem mk01_eq (p : HomPair K) (hp : p.s0 = 0) :
    Quot.mk (ProjEq K) ⟨0, 1, Or.inr one_ne_zero⟩ = Quot.mk _ p := by
  rw [mk_eq_iff]; show (0:K.carrier) * p.s1 = 1 * p.s0; rw [hp]; ring

theorem s1_ne (p : HomPair K) (hp : p.s0 = 0) : p.s1 ≠ 0 := by
  have := p.nonzero; simpa [hp] using this

/-! Part 3a -/
theorem p3a1 (q : TotalPt K B C) (ht : q.t = K.zero) :
    K.add q.w (K.mul K.im (C q.base)) = K.zero ∨ sub K q.w (K.mul K.im (C q.base)) = K.zero := by
  simp only [add_eq, mul_eq, zero_eq, sub_eq] at *
  have := uv q; rw [ht, zero_mul] at this
  exact mul_eq_zero.mp this

theorem p3a2 : IsBijection
    { q : TotalPt K B C // q.t = K.zero ∧ K.add q.w (K.mul K.im (C q.base)) = K.zero } X := by
  refine ⟨fun q => q.1.base, fun p => ⟨⟨p, 0, -(K.im * C p), ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · simp only [mul_eq, sub_eq]; linear_combination (C p * C p) * him
  · exact ⟨rfl, by simp only [add_eq, mul_eq, zero_eq]; ring⟩
  · rintro ⟨q, ht, hu⟩
    simp only [add_eq, mul_eq, zero_eq] at ht hu
    apply Subtype.ext
    exact totalPt_ext rfl ht.symm (by linear_combination -hu)

theorem p3a3 : IsBijection
    { q : TotalPt K B C // q.t = K.zero ∧ sub K q.w (K.mul K.im (C q.base)) = K.zero } X := by
  refine ⟨fun q => q.1.base, fun p => ⟨⟨p, 0, K.im * C p, ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · simp only [mul_eq, sub_eq]; linear_combination (C p * C p) * him
  · exact ⟨rfl, by simp only [sub_eq, mul_eq, zero_eq]; ring⟩
  · rintro ⟨q, ht, hv⟩
    simp only [sub_eq, mul_eq, zero_eq] at ht hv
    apply Subtype.ext
    exact totalPt_ext rfl ht.symm (by linear_combination -hv)

theorem p3a4 : IsBijection
    { q : TotalPt K B C // q.t = K.zero ∧
        K.add q.w (K.mul K.im (C q.base)) = K.zero ∧
        sub K q.w (K.mul K.im (C q.base)) = K.zero }
    { p : X // C p = K.zero } := by
  refine ⟨fun q => ⟨q.1.base, ?_⟩, fun p => ⟨⟨p.1, 0, 0, ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · obtain ⟨q, ht, hu, hv⟩ := q
    simp only [add_eq, sub_eq, mul_eq, zero_eq] at hu hv
    exact (c_zero hu hv).1
  · have hp := p.2; simp only [zero_eq] at hp
    simp only [mul_eq, sub_eq]; rw [hp]; ring
  · have hp := p.2; simp only [zero_eq] at hp
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [add_eq, sub_eq, mul_eq, zero_eq] <;> rw [hp] <;> ring
  · rintro ⟨q, ht, hu, hv⟩
    simp only [add_eq, sub_eq, mul_eq, zero_eq] at ht hu hv
    apply Subtype.ext
    exact totalPt_ext rfl ht.symm (c_zero hu hv).2.symm

/-! Part 3b -/
theorem p3b1 (q : TotalPt K B C)
    (hq : q.t ≠ K.zero ∨ B q.base ≠ K.zero ∨ C q.base ≠ K.zero) :
    ∃ r : SmallResPt K B C, r.pt = q ∧ ∀ r' : SmallResPt K B C, r'.pt = q → r' = r := by
  simp only [zero_eq] at hq
  have huv := uv q
  by_cases h : q.t ≠ 0 ∨ q.w + K.im * C q.base ≠ 0
  · refine ⟨⟨q, Quot.mk _ ⟨q.t, q.w + K.im * C q.base, h⟩, ?_, ?_⟩, rfl, ?_⟩
    · rw [projRel_mk]; show q.t * (q.w + K.im * C q.base) = _ * q.t; ring
    · rw [projRel_mk]; show q.t * B q.base = _ * (q.w - K.im * C q.base); rw [huv]
    · rintro ⟨q', proj, r1, r2⟩ hq'
      cases hq'
      obtain ⟨p, rfl⟩ := Quot.exists_rep proj
      refine smallRes_ext rfl ?_
      rw [projRel_mk] at r1
      exact (mk_eq_iff _ _).2 r1
  · push_neg at h
    have h' : q.w - K.im * C q.base ≠ 0 ∨ B q.base ≠ 0 := by
      by_contra hc; push_neg at hc
      have := c_zero h.2 hc.1
      rcases hq with h1 | h1 | h1
      · exact h1 h.1
      · exact h1 hc.2
      · exact h1 this.1
    refine ⟨⟨q, Quot.mk _ ⟨q.w - K.im * C q.base, B q.base, h'⟩, ?_, ?_⟩, rfl, ?_⟩
    · rw [projRel_mk]; show _ * (q.w + K.im * C q.base) = _ * q.t; rw [h.1, h.2]; ring
    · rw [projRel_mk]; show (q.w - K.im * C q.base) * B q.base = B q.base * (q.w - K.im * C q.base); ring
    · rintro ⟨q', proj, r1, r2⟩ hq'
      cases hq'
      obtain ⟨p, rfl⟩ := Quot.exists_rep proj
      refine smallRes_ext rfl ?_
      rw [projRel_mk] at r2
      exact (mk_eq_iff _ _).2 r2

theorem p3b2 (q : TotalPt K B C) (ht : q.t = K.zero) (hB : B q.base = K.zero)
    (hC : C q.base = K.zero) : IsBijection { r : SmallResPt K B C // r.pt = q } (Proj1 K) := by
  simp only [zero_eq] at ht hB hC
  have hw : q.w = 0 := by
    have := cover q; rw [ht, hB, hC] at this; simpa using this
  refine ⟨fun r => r.1.proj, fun ρ => ⟨⟨q, ρ, projRel_zero ρ ?_ ?_, projRel_zero ρ ?_ ?_⟩, rfl⟩,
    ?_, fun ρ => rfl⟩
  · show q.w + K.im * C q.base = 0; rw [hw, hC]; ring
  · exact ht
  · exact hB
  · show q.w - K.im * C q.base = 0; rw [hw, hC]; ring
  · rintro ⟨r, hr⟩
    apply Subtype.ext
    exact smallRes_ext hr.symm rfl

/-! Part 3c -/
theorem p3c1 (r : SmallResPt K B C) (ht : r.pt.t = K.zero) :
    projRel K r.proj K.one K.zero ∨ K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
  obtain ⟨q, proj, r1, r2⟩ := r
  obtain ⟨p, rfl⟩ := Quot.exists_rep proj
  simp only [zero_eq, one_eq, add_eq, mul_eq] at ht ⊢
  rw [projRel_mk] at r1 ⊢
  change p.s0 * (q.w + K.im * C q.base) = p.s1 * q.t at r1
  rw [ht, mul_zero] at r1
  rcases mul_eq_zero.mp r1 with h | h
  · left; rw [h]; ring
  · right; exact h

theorem p3c2 : IsBijection
    { r : SmallResPt K B C // r.pt.t = K.zero ∧ projRel K r.proj K.one K.zero } X := by
  refine ⟨fun r => r.1.pt.base, fun p => ⟨⟨⟨p, 0, K.im * C p, ?_⟩,
    Quot.mk _ ⟨0, 1, Or.inr one_ne_zero⟩, ?_, ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · simp only [mul_eq, sub_eq]; linear_combination (C p * C p) * him
  · rw [projRel_mk]; show (0:K.carrier) * _ = 1 * 0; ring
  · rw [projRel_mk]; show (0:K.carrier) * _ = 1 * (K.im * C p - K.im * C p); ring
  · refine ⟨rfl, ?_⟩; rw [projRel_mk]; show (0:K.carrier) * 1 = 1 * 0; ring
  · intro a
    obtain ⟨⟨q, proj, r1, r2⟩, ht, hp⟩ := a
    apply Subtype.ext
    simp only [zero_eq, one_eq] at ht hp
    induction proj using Quot.ind with | mk pp => ?_
    rw [projRel_mk] at r2 hp
    change pp.s0 * B q.base = pp.s1 * (q.w - K.im * C q.base) at r2
    have hp0 : pp.s0 = 0 := by simpa using hp
    rw [hp0, zero_mul] at r2
    have hv : q.w - K.im * C q.base = 0 := by
      rcases mul_eq_zero.mp r2.symm with h | h
      · exact absurd h (s1_ne pp hp0)
      · exact h
    refine smallRes_ext (totalPt_ext rfl ht.symm (by linear_combination -hv)) ?_
    exact mk01_eq pp hp0

theorem p3c3 : IsBijection
    { r : SmallResPt K B C // r.pt.t = K.zero ∧
        K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
    (BlowUpPt K B C) := by
  refine ⟨fun r => ⟨r.1.pt.base, scaleP _ kne r.1.proj, ?_⟩,
    fun b => ⟨⟨⟨b.base, 0, -(K.im * C b.base), ?_⟩, scaleP _ kne' b.proj, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨q, proj, r1, r2⟩, ht, hu⟩ := r
    simp only [zero_eq, add_eq, mul_eq] at ht hu
    rw [projRel_scale]
    have : sub K q.w (K.mul K.im (C q.base)) = -2 * K.im * C q.base := by
      simp only [sub_eq, mul_eq]; linear_combination hu
    rw [this] at r2
    exact r2
  · simp only [mul_eq, sub_eq]; linear_combination (C b.base * C b.base) * him
  · exact projRel_zero _ (by show -(K.im * C b.base) + K.im * C b.base = 0; ring) rfl
  · rw [projRel_scale]
    have : K.im / 2 * sub K (-(K.im * C b.base)) (K.mul K.im (C b.base)) = C b.base := by
      simp only [sub_eq, mul_eq]; field_simp [two_ne]; linear_combination (-(2:K.carrier) * C b.base) * him
    rw [this]; exact b.rel
  · refine ⟨rfl, ?_⟩; show -(K.im * C b.base) + K.im * C b.base = 0; ring
  · rintro ⟨⟨q, proj, r1, r2⟩, ht, hu⟩
    simp only [zero_eq, add_eq, mul_eq] at ht hu
    apply Subtype.ext
    exact smallRes_ext (totalPt_ext rfl ht.symm (by linear_combination -hu))
      (scaleP_scaleP _ _ kne kne' kk1 _)
  · intro b
    exact blowUp_ext rfl (scaleP_scaleP _ _ kne' kne kk2 _)

theorem p3c4 : IsBijection
    { r : SmallResPt K B C // r.pt.t = K.zero ∧
        projRel K r.proj K.one K.zero ∧
        K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
    { p : X // C p = K.zero } := by
  refine ⟨fun r => ⟨r.1.pt.base, ?_⟩, fun p => ⟨⟨⟨p.1, 0, 0, ?_⟩,
    Quot.mk _ ⟨0, 1, Or.inr one_ne_zero⟩, ?_, ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · obtain ⟨⟨q, proj, r1, r2⟩, ht, hp, hu⟩ := r
    obtain ⟨p, rfl⟩ := Quot.exists_rep proj
    simp only [zero_eq, one_eq, add_eq, mul_eq] at ht hp hu ⊢
    rw [projRel_mk] at r2 hp
    change p.s0 * B q.base = p.s1 * (q.w - K.im * C q.base) at r2
    have hp0 : p.s0 = 0 := by simpa using hp
    rw [hp0, zero_mul] at r2
    have hv : q.w - K.im * C q.base = 0 := by
      rcases mul_eq_zero.mp r2.symm with h | h
      · exact absurd h (s1_ne p hp0)
      · exact h
    exact (c_zero hu hv).1
  · have hp := p.2; simp only [zero_eq] at hp
    simp only [mul_eq, sub_eq]; rw [hp]; ring
  · have hp := p.2; simp only [zero_eq] at hp
    rw [projRel_mk]; show (0:K.carrier) * (0 + K.im * C p.1) = 1 * 0; ring
  · have hp := p.2; simp only [zero_eq] at hp
    rw [projRel_mk]; show (0:K.carrier) * B p.1 = 1 * (0 - K.im * C p.1); rw [hp]; ring
  · have hp := p.2; simp only [zero_eq] at hp
    refine ⟨rfl, ?_, ?_⟩
    · rw [projRel_mk]; show (0:K.carrier) * 1 = 1 * 0; ring
    · show (0:K.carrier) + K.im * C p.1 = 0; rw [hp]; ring
  · rintro ⟨⟨q, proj, r1, r2⟩, ht, hp, hu⟩
    obtain ⟨p, rfl⟩ := Quot.exists_rep proj
    simp only [zero_eq, one_eq, add_eq, mul_eq] at ht hp hu
    rw [projRel_mk] at r2 hp
    change p.s0 * B q.base = p.s1 * (q.w - K.im * C q.base) at r2
    have hp0 : p.s0 = 0 := by simpa using hp
    rw [hp0, zero_mul] at r2
    have hv : q.w - K.im * C q.base = 0 := by
      rcases mul_eq_zero.mp r2.symm with h | h
      · exact absurd h (s1_ne p hp0)
      · exact h
    apply Subtype.ext
    exact smallRes_ext (totalPt_ext rfl ht.symm (c_zero hu hv).2.symm) (mk01_eq p hp0)

/-! Part 3d (flop) -/
theorem p3d1 (r : FlopResPt K B C) (ht : r.pt.t = K.zero) :
    projRel K r.proj K.one K.zero ∨ sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero := by
  obtain ⟨q, proj, r1, r2⟩ := r
  obtain ⟨p, rfl⟩ := Quot.exists_rep proj
  simp only [zero_eq, one_eq, sub_eq, mul_eq] at ht ⊢
  rw [projRel_mk] at r1 ⊢
  change p.s0 * (q.w - K.im * C q.base) = p.s1 * q.t at r1
  rw [ht, mul_zero] at r1
  rcases mul_eq_zero.mp r1 with h | h
  · left; rw [h]; ring
  · right; exact h

theorem p3d2 : IsBijection
    { r : FlopResPt K B C // r.pt.t = K.zero ∧ projRel K r.proj K.one K.zero } X := by
  refine ⟨fun r => r.1.pt.base, fun p => ⟨⟨⟨p, 0, -(K.im * C p), ?_⟩,
    Quot.mk _ ⟨0, 1, Or.inr one_ne_zero⟩, ?_, ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · simp only [mul_eq, sub_eq]; linear_combination (C p * C p) * him
  · rw [projRel_mk]; show (0:K.carrier) * _ = 1 * 0; ring
  · rw [projRel_mk]; show (0:K.carrier) * _ = 1 * (-(K.im * C p) + K.im * C p); ring
  · refine ⟨rfl, ?_⟩; rw [projRel_mk]; show (0:K.carrier) * 1 = 1 * 0; ring
  · intro a
    obtain ⟨⟨q, proj, r1, r2⟩, ht, hp⟩ := a
    apply Subtype.ext
    simp only [zero_eq, one_eq] at ht hp
    induction proj using Quot.ind with | mk pp => ?_
    rw [projRel_mk] at r2 hp
    change pp.s0 * B q.base = pp.s1 * (q.w + K.im * C q.base) at r2
    have hp0 : pp.s0 = 0 := by simpa using hp
    rw [hp0, zero_mul] at r2
    have hu : q.w + K.im * C q.base = 0 := by
      rcases mul_eq_zero.mp r2.symm with h | h
      · exact absurd h (s1_ne pp hp0)
      · exact h
    refine flopRes_ext (totalPt_ext rfl ht.symm (by linear_combination -hu)) ?_
    exact mk01_eq pp hp0

theorem p3d3 : IsBijection
    { r : FlopResPt K B C // r.pt.t = K.zero ∧
        sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
    (BlowUpPt K B C) := by
  refine ⟨fun r => ⟨r.1.pt.base, scaleP _ lne r.1.proj, ?_⟩,
    fun b => ⟨⟨⟨b.base, 0, K.im * C b.base, ?_⟩, scaleP _ lne' b.proj, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨q, proj, r1, r2⟩, ht, hv⟩ := r
    simp only [zero_eq, sub_eq, mul_eq] at ht hv
    rw [projRel_scale]
    have : K.add q.w (K.mul K.im (C q.base)) = 2 * K.im * C q.base := by
      simp only [add_eq, mul_eq]; linear_combination hv
    rw [this] at r2
    exact r2
  · simp only [mul_eq, sub_eq]; linear_combination (C b.base * C b.base) * him
  · exact projRel_zero _ (by show K.im * C b.base - K.im * C b.base = 0; ring) rfl
  · rw [projRel_scale]
    have : -K.im / 2 * K.add (K.im * C b.base) (K.mul K.im (C b.base)) = C b.base := by
      simp only [add_eq, mul_eq]; field_simp [two_ne]
      linear_combination (-(2:K.carrier) * C b.base) * him
    rw [this]; exact b.rel
  · refine ⟨rfl, ?_⟩; show K.im * C b.base - K.im * C b.base = 0; ring
  · rintro ⟨⟨q, proj, r1, r2⟩, ht, hv⟩
    simp only [zero_eq, sub_eq, mul_eq] at ht hv
    apply Subtype.ext
    exact flopRes_ext (totalPt_ext rfl ht.symm (by linear_combination -hv))
      (scaleP_scaleP _ _ lne lne' ll1 _)
  · intro b
    exact blowUp_ext rfl (scaleP_scaleP _ _ lne' lne ll2 _)

theorem p3d4 : IsBijection
    { r : FlopResPt K B C // r.pt.t = K.zero ∧
        projRel K r.proj K.one K.zero ∧
        sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
    { p : X // C p = K.zero } := by
  refine ⟨fun r => ⟨r.1.pt.base, ?_⟩, fun p => ⟨⟨⟨p.1, 0, 0, ?_⟩,
    Quot.mk _ ⟨0, 1, Or.inr one_ne_zero⟩, ?_, ?_⟩, ?_⟩, ?_, fun p => rfl⟩
  · obtain ⟨⟨q, proj, r1, r2⟩, ht, hp, hv⟩ := r
    induction proj using Quot.ind with | mk pp => ?_
    simp only [zero_eq, one_eq, sub_eq, mul_eq] at ht hp hv ⊢
    rw [projRel_mk] at r2 hp
    change pp.s0 * B q.base = pp.s1 * (q.w + K.im * C q.base) at r2
    have hp0 : pp.s0 = 0 := by simpa using hp
    rw [hp0, zero_mul] at r2
    have hu : q.w + K.im * C q.base = 0 := by
      rcases mul_eq_zero.mp r2.symm with h | h
      · exact absurd h (s1_ne pp hp0)
      · exact h
    exact (c_zero hu hv).1
  · have hp := p.2; simp only [zero_eq] at hp
    simp only [mul_eq, sub_eq]; rw [hp]; ring
  · have hp := p.2; simp only [zero_eq] at hp
    rw [projRel_mk]; show (0:K.carrier) * (0 - K.im * C p.1) = 1 * 0; ring
  · have hp := p.2; simp only [zero_eq] at hp
    rw [projRel_mk]; show (0:K.carrier) * B p.1 = 1 * (0 + K.im * C p.1); rw [hp]; ring
  · have hp := p.2; simp only [zero_eq] at hp
    refine ⟨rfl, ?_, ?_⟩
    · rw [projRel_mk]; show (0:K.carrier) * 1 = 1 * 0; ring
    · show (0:K.carrier) - K.im * C p.1 = 0; rw [hp]; ring
  · intro a
    obtain ⟨⟨q, proj, r1, r2⟩, ht, hp, hv⟩ := a
    apply Subtype.ext
    induction proj using Quot.ind with | mk pp => ?_
    simp only [zero_eq, one_eq, sub_eq, mul_eq] at ht hp hv
    rw [projRel_mk] at r2 hp
    change pp.s0 * B q.base = pp.s1 * (q.w + K.im * C q.base) at r2
    have hp0 : pp.s0 = 0 := by simpa using hp
    rw [hp0, zero_mul] at r2
    have hu : q.w + K.im * C q.base = 0 := by
      rcases mul_eq_zero.mp r2.symm with h | h
      · exact absurd h (s1_ne pp hp0)
      · exact h
    refine flopRes_ext (totalPt_ext rfl ht.symm (c_zero hu hv).2.symm) ?_
    exact mk01_eq pp hp0

end

/-! Part 2: charts -/
section charts
variable {K : BaseField}

theorem hinv2 : (2:K.carrier)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne

theorem p2a (r : SmallResPt K (Prod.fst : K.carrier × K.carrier → K.carrier) Prod.snd) :
    (∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero) ∨
    (∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero) := by
  obtain ⟨p, hp⟩ := Quot.exists_rep r.proj
  rcases p.nonzero with h | h
  · exact Or.inl ⟨p, hp, h⟩
  · exact Or.inr ⟨p, hp, h⟩

theorem p2b : IsBijection
    { r : SmallResPt K (Prod.fst : K.carrier × K.carrier → K.carrier) Prod.snd //
        ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero }
    (K.carrier × K.carrier × K.carrier) := by
  refine ⟨fun r => (r.1.pt.t, r.1.pt.w - K.im * r.1.pt.base.2, ratio r.1.proj),
    fun x => ⟨⟨⟨(x.2.2 * x.2.1, -K.im * (x.2.2 * x.1 - x.2.1) / 2), x.1,
      (x.2.2 * x.1 + x.2.1) / 2, ?_⟩, Quot.mk _ ⟨1, x.2.2, Or.inl one_ne_zero⟩, ?_, ?_⟩,
      ⟨1, x.2.2, Or.inl one_ne_zero⟩, rfl, one_ne_zero⟩, ?_, ?_⟩
  · simp only [mul_eq, sub_eq]
    linear_combination ((x.2.2 * x.1 - x.2.1) ^ 2 * (2:K.carrier)⁻¹ ^ 2) * him + ((x.2.2 * x.1) * x.2.1 * (2 * (2:K.carrier)⁻¹ + 1)) * hinv2
  · rw [projRel_mk]
    show (1:K.carrier) * ((x.2.2 * x.1 + x.2.1) / 2 + K.im * (-K.im * (x.2.2 * x.1 - x.2.1) / 2))
      = x.2.2 * x.1
    linear_combination (-(x.2.2 * x.1 - x.2.1) * (2:K.carrier)⁻¹) * him + (x.2.2 * x.1) * hinv2
  · rw [projRel_mk]
    show (1:K.carrier) * (x.2.2 * x.2.1)
      = x.2.2 * ((x.2.2 * x.1 + x.2.1) / 2 - K.im * (-K.im * (x.2.2 * x.1 - x.2.1) / 2))
    linear_combination (-x.2.2 * (x.2.2 * x.1 - x.2.1) * (2:K.carrier)⁻¹) * him - (x.2.2 * x.2.1) * hinv2
  · rintro ⟨⟨⟨⟨b1, b2⟩, t, w, hc⟩, proj, r1, r2⟩, ⟨p, hp, hp0⟩⟩
    simp only [zero_eq] at hp0
    change Quot.mk (ProjEq K) p = proj at hp
    rw [← hp, projRel_mk] at r1 r2
    change p.s0 * (w + K.im * b2) = p.s1 * t at r1
    change p.s0 * b1 = p.s1 * (w - K.im * b2) at r2
    have hr : ratio proj = p.s1 / p.s0 := by rw [← hp]; rfl
    have hu : p.s1 / p.s0 * t = w + K.im * b2 := by
      field_simp; linear_combination -r1
    have hb : p.s1 / p.s0 * (w - K.im * b2) = b1 := by
      field_simp; linear_combination -r2
    apply Subtype.ext
    refine smallRes_ext (totalPt_ext (Prod.ext ?_ ?_) rfl ?_) ?_
    · show ratio proj * (w - K.im * b2) = b1
      rw [hr, hb]
    · show -K.im * (ratio proj * t - (w - K.im * b2)) / 2 = b2
      rw [hr, hu]; linear_combination (-2 * b2 * (2:K.carrier)⁻¹) * him + b2 * hinv2
    · show (ratio proj * t + (w - K.im * b2)) / 2 = w
      rw [hr, hu]; linear_combination w * hinv2
    · show Quot.mk _ ⟨1, ratio proj, _⟩ = proj
      refine Eq.trans ((mk_eq_iff _ p).2 ?_) hp
      show (1:K.carrier) * p.s1 = ratio proj * p.s0
      rw [hr]; field_simp
  · intro x
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (x.2.2 * x.1 + x.2.1) / 2 - K.im * (-K.im * (x.2.2 * x.1 - x.2.1) / 2) = x.2.1
      linear_combination ((x.2.2 * x.1 - x.2.1) * (2:K.carrier)⁻¹) * him + x.2.1 * hinv2
    · show x.2.2 / 1 = x.2.2
      rw [div_one]

theorem p2c : IsBijection
    { r : SmallResPt K (Prod.fst : K.carrier × K.carrier → K.carrier) Prod.snd //
        ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero }
    (K.carrier × K.carrier × K.carrier) := by
  refine ⟨fun r => (r.1.pt.w + K.im * r.1.pt.base.2, r.1.pt.base.1, iratio r.1.proj),
    fun x => ⟨⟨⟨(x.2.1, -K.im * (x.1 - x.2.2 * x.2.1) / 2), x.2.2 * x.1,
      (x.1 + x.2.2 * x.2.1) / 2, ?_⟩, Quot.mk _ ⟨x.2.2, 1, Or.inr one_ne_zero⟩, ?_, ?_⟩,
      ⟨x.2.2, 1, Or.inr one_ne_zero⟩, rfl, one_ne_zero⟩, ?_, ?_⟩
  · simp only [mul_eq, sub_eq]
    linear_combination ((x.1 - x.2.2 * x.2.1) ^ 2 * (2:K.carrier)⁻¹ ^ 2) * him + (x.1 * (x.2.2 * x.2.1) * (2 * (2:K.carrier)⁻¹ + 1)) * hinv2
  · rw [projRel_mk]
    show x.2.2 * ((x.1 + x.2.2 * x.2.1) / 2 + K.im * (-K.im * (x.1 - x.2.2 * x.2.1) / 2))
      = 1 * (x.2.2 * x.1)
    linear_combination (-x.2.2 * (x.1 - x.2.2 * x.2.1) * (2:K.carrier)⁻¹) * him + (x.2.2 * x.1) * hinv2
  · rw [projRel_mk]
    show x.2.2 * x.2.1
      = 1 * ((x.1 + x.2.2 * x.2.1) / 2 - K.im * (-K.im * (x.1 - x.2.2 * x.2.1) / 2))
    linear_combination (-(x.1 - x.2.2 * x.2.1) * (2:K.carrier)⁻¹) * him - (x.2.2 * x.2.1) * hinv2
  · rintro ⟨⟨⟨⟨b1, b2⟩, t, w, hc⟩, proj, r1, r2⟩, ⟨p, hp, hp0⟩⟩
    simp only [zero_eq] at hp0
    change Quot.mk (ProjEq K) p = proj at hp
    rw [← hp, projRel_mk] at r1 r2
    change p.s0 * (w + K.im * b2) = p.s1 * t at r1
    change p.s0 * b1 = p.s1 * (w - K.im * b2) at r2
    have hr : iratio proj = p.s0 / p.s1 := by rw [← hp]; rfl
    have ht : p.s0 / p.s1 * (w + K.im * b2) = t := by
      field_simp; linear_combination r1
    have hv : p.s0 / p.s1 * b1 = w - K.im * b2 := by
      field_simp; linear_combination r2
    apply Subtype.ext
    refine smallRes_ext (totalPt_ext (Prod.ext rfl ?_) ?_ ?_) ?_
    · show -K.im * ((w + K.im * b2) - iratio proj * b1) / 2 = b2
      rw [hr, hv]; linear_combination (-2 * b2 * (2:K.carrier)⁻¹) * him + b2 * hinv2
    · show iratio proj * (w + K.im * b2) = t
      rw [hr, ht]
    · show ((w + K.im * b2) + iratio proj * b1) / 2 = w
      rw [hr, hv]; linear_combination w * hinv2
    · show Quot.mk _ ⟨iratio proj, 1, _⟩ = proj
      refine Eq.trans ((mk_eq_iff _ p).2 ?_) hp
      show iratio proj * p.s1 = 1 * p.s0
      rw [hr]; field_simp
  · intro x
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show (x.1 + x.2.2 * x.2.1) / 2 + K.im * (-K.im * (x.1 - x.2.2 * x.2.1) / 2) = x.1
      linear_combination (-(x.1 - x.2.2 * x.2.1) * (2:K.carrier)⁻¹) * him + x.1 * hinv2
    · show x.2.2 / 1 = x.2.2
      rw [div_one]

end charts

theorem p1 (K : BaseField) (x y t w : K.carrier) :
    (K.neg t = K.zero ∧ K.mul (K.add K.one K.one) y = K.zero ∧
      K.neg x = K.zero ∧ K.mul (K.add K.one K.one) w = K.zero) ↔
    (x = K.zero ∧ y = K.zero ∧ t = K.zero ∧ w = K.zero) := by
  simp only [neg_eq, mul_eq, add_eq, one_eq, zero_eq, neg_eq_zero, one_add_one_eq_two,
    mul_eq_zero, two_ne, false_or]
  tauto

end OMA.P_mo_132502

open OMA.P_mo_132502 in
/-- Build a `Field` instance from the axioms, then explicit inverse maps; projective classes
are handled through the equivalence `ProjEq` and the ratios `s1/s0`, `s0/s1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_132502.main := by
  intro K
  refine ⟨p1 K, ⟨p2a, p2b, p2c⟩, fun X B C => ⟨⟨p3a1, p3a2, p3a3, p3a4⟩, ⟨p3b1, p3b2⟩,
    ⟨p3c1, p3c2, p3c3, p3c4⟩, ⟨p3d1, p3d2, p3d3, p3d4⟩⟩⟩
