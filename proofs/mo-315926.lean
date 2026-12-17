import OMAStatements.S_mo_315926
import Mathlib

namespace OMA.P_mo_315926
open OMA.S_mo_315926

theorem mul_zero' (R : CRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.mul_add, R.zero_add]
  calc R.mul a R.zero = R.add (R.mul a R.zero) R.zero := (R.add_zero _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
        rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) := by
        rw [R.add_assoc]
    _ = R.zero := by rw [← h, R.add_neg]

def inst (R : CRingData) : CommRing R.Carrier where
  add := R.add
  add_assoc := R.add_assoc
  zero := R.zero
  zero_add := R.zero_add
  add_zero := R.add_zero
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg := R.neg
  neg_add_cancel := fun a => by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  add_comm := R.add_comm
  mul := R.mul
  left_distrib := R.mul_add
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact mul_zero' R a
  mul_zero := mul_zero' R
  mul_assoc := R.mul_assoc
  one := R.one
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm

end OMA.P_mo_315926

open OMA.S_mo_315926 OMA.P_mo_315926 in
/-- Over any ring, (λ, μ) ↦ (λ, -μ) identifies Hecke points with blow-up points; away from the
center the point [u : a - x] is the unique solution; on the center every pair works; for an
invertible ideal (u, x-a) = d·(c₁, c₂) the point [c₁ : -c₂] is unique via the non-zerodivisor. -/
theorem OMA.solution : type_of% @OMA.S_mo_315926.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R a u x
    let _ := inst R
    have hA : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have hM : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have hN : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
    have hS : ∀ a b : R.Carrier, R.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
    have h0 : R.zero = 0 := rfl
    have h1 : R.one = 1 := rfl
    refine ⟨fun p => ⟨⟨p.pair.lam, -p.pair.mu, p.pair.cofR, -p.pair.cofS, ?_⟩, ?_⟩,
      fun q => ⟨⟨q.pair.lam, -q.pair.mu, q.pair.cofR, -q.pair.cofS, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · have := p.pair.unimod; simp only [hA, hM, h1] at this ⊢; linear_combination this
    · have := p.rel; simp only [hA, hM, hS, h0] at this ⊢; linear_combination this
    · have := q.pair.unimod; simp only [hA, hM, h1] at this ⊢; linear_combination this
    · have := q.rel; simp only [hA, hM, hS, h0] at this ⊢; linear_combination this
    · intro p; refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp only [hM, h1] <;> ring
    · intro q; refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp only [hM, h1] <;> ring
    · intro p₁ p₂
      constructor
      · rintro ⟨c, c', hc, hl, hm⟩
        refine ⟨c, c', hc, hl, ?_⟩
        simp only [hM] at hm ⊢; rw [hm]; ring
      · rintro ⟨c, c', hc, hl, hm⟩
        refine ⟨c, c', hc, hl, ?_⟩
        simp only [hM] at hm ⊢; linear_combination -hm
  · intro K a u x hne
    let _ := inst K.toCRingData
    have hA : ∀ a b : K.Carrier, K.add a b = a + b := fun _ _ => rfl
    have hM : ∀ a b : K.Carrier, K.mul a b = a * b := fun _ _ => rfl
    have hS : ∀ a b : K.Carrier, K.toCRingData.sub a b = a - b :=
      fun a b => (sub_eq_add_neg a b).symm
    have h0 : K.zero = 0 := rfl
    have h1 : K.one = 1 := rfl
    have hrel0 : (u * (x - a)) + (-(x - a)) * u = 0 := by ring
    rcases hne with hu | hxa
    · have hi : u * K.inv u = 1 := K.mul_inv u hu
      refine ⟨⟨⟨u, -(x - a), K.inv u, 0, ?_⟩, ?_⟩, ?_⟩
      · simp only [hA, hM, h1]; linear_combination hi
      · simp only [hA, hM, hS, h0]; exact hrel0
      · intro q
        have rel := q.rel
        have U := q.pair.unimod
        simp only [hA, hM, hS, h0, h1] at rel U
        refine ⟨q.pair.lam * K.inv u, q.pair.cofR * u - q.pair.cofS * (x - a), ?_, ?_, ?_⟩ <;>
          simp only [hM, h1]
        · linear_combination (q.pair.cofR * q.pair.lam + q.pair.cofS * q.pair.mu) * hi
            - q.pair.cofS * K.inv u * rel + U
        · linear_combination (-q.pair.lam) * hi
        · linear_combination (-q.pair.mu) * hi + K.inv u * rel
    · have hxa' : x - a ≠ 0 := by
        intro h; apply hxa; rw [← sub_eq_zero]; exact h
      have hj : (x - a) * K.inv (x - a) = 1 := by
        have := K.mul_inv (K.toCRingData.sub x a) (by rw [hS, h0]; exact hxa')
        simpa only [hS, hM, h1] using this
      refine ⟨⟨⟨u, -(x - a), 0, -K.inv (x - a), ?_⟩, ?_⟩, ?_⟩
      · simp only [hA, hM, h1]; linear_combination hj
      · simp only [hA, hM, hS, h0]; exact hrel0
      · intro q
        have rel := q.rel
        have U := q.pair.unimod
        simp only [hA, hM, hS, h0, h1] at rel U
        refine ⟨-q.pair.mu * K.inv (x - a), q.pair.cofR * u - q.pair.cofS * (x - a),
          ?_, ?_, ?_⟩ <;> simp only [hM, h1]
        · linear_combination (q.pair.cofR * q.pair.lam + q.pair.cofS * q.pair.mu) * hj
            + U - K.inv (x - a) * q.pair.cofR * rel
        · linear_combination (-q.pair.lam) * hj + K.inv (x - a) * rel
        · linear_combination (-q.pair.mu) * hj
  · intro R a u x ⟨hu, hx⟩ p
    refine ⟨⟨p, ?_⟩, rfl⟩
    let _ := inst R
    have hA : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have hM : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have hS : ∀ a b : R.Carrier, R.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
    have h0 : R.zero = 0 := rfl
    rw [hx]; simp only [hA, hM, hS, h0] at hu ⊢; rw [hu]; ring
  · intro R a u x W
    let _ := inst R
    have hA : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
    have hM : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
    have hS : ∀ a b : R.Carrier, R.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
    have h0 : R.zero = 0 := rfl
    have h1 : R.one = 1 := rfl
    have eu := W.eq_u
    have ex := W.eq_xa
    have hU := W.cof.unimod
    simp only [hA, hM, hS, h0, h1] at eu ex hU
    refine ⟨⟨⟨W.cof.lam, -W.cof.mu, W.cof.cofR, -W.cof.cofS, ?_⟩, ?_⟩, ?_⟩
    · simp only [hA, hM, h1]; linear_combination hU
    · simp only [hA, hM, hS, h0]
      linear_combination W.cof.lam * ex - W.cof.mu * eu
    · intro q
      have rel := q.rel
      have U := q.pair.unimod
      simp only [hA, hM, hS, h0, h1] at rel U
      have z : q.pair.lam * W.cof.mu + q.pair.mu * W.cof.lam = 0 := by
        apply W.nzd
        simp only [hM, h0]
        linear_combination rel - q.pair.lam * ex - q.pair.mu * eu
      refine ⟨W.cof.cofR * q.pair.lam - W.cof.cofS * q.pair.mu,
        q.pair.cofR * W.cof.lam - q.pair.cofS * W.cof.mu, ?_, ?_, ?_⟩ <;> simp only [hM, h1]
      · linear_combination (q.pair.cofR * q.pair.lam + q.pair.cofS * q.pair.mu) * hU
          - (q.pair.cofR * W.cof.cofS + q.pair.cofS * W.cof.cofR) * z + U
      · linear_combination (-q.pair.lam) * hU + W.cof.cofS * z
      · linear_combination (-q.pair.mu) * hU + W.cof.cofR * z
