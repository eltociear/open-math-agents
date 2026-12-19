import OMAStatements.S_mo_230262
import Mathlib

namespace OMA.P_mo_230262

open OMA.S_mo_230262

/-! Part 1 -/

theorem part1 (R : Type) [CommRing R] (p : Nat) (hp : 1 ≤ p) (a : R) (γ : Nat → R) :
    (∀ n, curveFrobenius p (curveVerschiebung p γ) n = (p : R) * γ n) ∧
    (∀ n, curveFrobenius p (curveHomothety a γ) n
      = curveHomothety (a ^ p) (curveFrobenius p γ) n) ∧
    (∀ n, curveHomothety a (curveVerschiebung p γ) n
      = curveVerschiebung p (curveHomothety (a ^ p) γ) n) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · have h1 : p * (n + 1) - 1 + 1 = p * (n + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos n))
    simp only [curveFrobenius, curveVerschiebung, h1]
    rw [if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ hp, Nat.add_sub_cancel]
  · have h1 : p * (n + 1) - 1 + 1 = p * (n + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos n))
    simp only [curveFrobenius, curveHomothety, h1]
    rw [← pow_mul]
    ring
  · simp only [curveHomothety, curveVerschiebung]
    by_cases h : p ∣ n + 1
    · rw [if_pos h, if_pos h]
      obtain ⟨c, hc⟩ := h
      have hc0 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hc
          omega
        · exact h0
      have e1 : (n + 1) / p = c := by
        rw [hc]
        exact Nat.mul_div_cancel_left c hp
      rw [e1, Nat.sub_add_cancel hc0, ← pow_mul, ← hc]
    · rw [if_neg h, if_neg h, mul_zero]

/-! Iterated automorphisms -/

theorem iterAut_zero {W : Type} (σ σInv : W → W) (x : W) : iterAut σ σInv 0 x = x := rfl
theorem iterAut_one {W : Type} (σ σInv : W → W) (x : W) : iterAut σ σInv 1 x = σ x := rfl
theorem iterAut_neg_one {W : Type} (σ σInv : W → W) (x : W) :
    iterAut σ σInv (-1) x = σInv x := rfl

section ring
variable {W : Type} [CommRing W]


theorem rep_eq {α : Type} (f : α → α) (n : ℕ) (x : α) : Nat.repeat f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem pow_apply (e : RingAut W) (n : ℕ) (x : W) : (e ^ n) x = (⇑e)^[n] x := by
  induction n with
  | zero =>
    rw [pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

theorem ia (e : RingAut W) (n : ℤ) (x : W) : iterAut e e.symm n x = (e ^ n) x := by
  cases n with
  | ofNat k =>
    show Nat.repeat e k x = (e ^ (k : ℤ)) x
    rw [zpow_natCast, rep_eq, pow_apply]
  | negSucc k =>
    show Nat.repeat e.symm (k + 1) x = (e ^ Int.negSucc k) x
    rw [zpow_negSucc, rep_eq, ← inv_pow, pow_apply]
    rfl

theorem zc (e : RingAut W) (m n : ℤ) (x : W) : (e ^ m) ((e ^ n) x) = (e ^ (m + n)) x := by
  rw [zpow_add]
  rfl

theorem fixp (e : RingAut W) (p : W) (hp : e p = p) (n : ℤ) : (e ^ n) p = p := by
  have hn : ∀ k : ℕ, (e ^ k) p = p := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      rfl
    | succ k ih =>
      rw [pow_succ]
      show (e ^ k) (e p) = p
      rw [hp, ih]
  cases n with
  | ofNat k =>
    show (e ^ (k : ℤ)) p = p
    rw [zpow_natCast]
    exact hn k
  | negSucc k =>
    rw [zpow_negSucc]
    show (e ^ (k + 1)).symm p = p
    rw [RingEquiv.symm_apply_eq]
    exact (hn (k + 1)).symm

theorem ov_cocycle (a b c : ℤ) :
    dOverlap a b + dOverlap (a + b) c = dOverlap a (b + c) + dOverlap b c := by
  unfold dOverlap
  omega

theorem ov_neg (a b : ℤ) : dOverlap (-b) (-a) = dOverlap a b := by
  unfold dOverlap
  omega

@[simp] theorem ov_zero_left (n : ℤ) : dOverlap 0 n = 0 := by
  unfold dOverlap
  omega

@[simp] theorem ov_zero_right (n : ℤ) : dOverlap n 0 = 0 := by
  unfold dOverlap
  omega

theorem ov_one_neg : dOverlap 1 (-1) = 1 := by decide
theorem ov_neg_one : dOverlap (-1) 1 = 1 := by decide

/-! Monomials -/

def mm (e : RingAut W) (p : W) (t₁ t₂ : Int × W) : Int × W :=
  (t₁.1 + t₂.1, p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut e e.symm t₁.1 t₂.2)

def tm (e : RingAut W) (t : Int × W) : Int × W := (-t.1, iterAut e e.symm (-t.1) t.2)

theorem dMul_eq (e : RingAut W) (p : W) (x y : RawD W) :
    dMul e e.symm p x y = x.flatMap (fun a => y.map (mm e p a)) := rfl

theorem dTau_eq (e : RingAut W) (x : RawD W) : dTau e e.symm x = x.map (tm e) := rfl

theorem mm_assoc (e : RingAut W) (p : W) (hp : e p = p) (a b c : Int × W) :
    mm e p (mm e p a b) c = mm e p a (mm e p b c) := by
  have hpow : p ^ dOverlap (a.1 + b.1) c.1 * p ^ dOverlap a.1 b.1
      = p ^ dOverlap a.1 (b.1 + c.1) * p ^ dOverlap b.1 c.1 := by
    rw [← pow_add, ← pow_add, add_comm (dOverlap (a.1 + b.1) c.1), ov_cocycle]
  refine Prod.ext (add_assoc _ _ _) ?_
  show p ^ dOverlap (a.1 + b.1) c.1 * (p ^ dOverlap a.1 b.1 * a.2 * iterAut e e.symm a.1 b.2)
        * iterAut e e.symm (a.1 + b.1) c.2
      = p ^ dOverlap a.1 (b.1 + c.1) * a.2
        * iterAut e e.symm a.1 (p ^ dOverlap b.1 c.1 * b.2 * iterAut e e.symm b.1 c.2)
  simp only [ia, map_mul, map_pow, fixp e p hp, zc]
  linear_combination (a.2 * (e ^ a.1) b.2 * (e ^ (a.1 + b.1)) c.2) * hpow

theorem tau_mm (e : RingAut W) (p : W) (hp : e p = p) (a b : Int × W) :
    tm e (mm e p a b) = mm e p (tm e b) (tm e a) := by
  refine Prod.ext (neg_add_rev _ _) ?_
  show iterAut e e.symm (-(a.1 + b.1)) (p ^ dOverlap a.1 b.1 * a.2 * iterAut e e.symm a.1 b.2)
      = p ^ dOverlap (-b.1) (-a.1) * iterAut e e.symm (-b.1) b.2
        * iterAut e e.symm (-b.1) (iterAut e e.symm (-a.1) a.2)
  simp only [ia, map_mul, map_pow, fixp e p hp, zc, ov_neg]
  rw [show -(a.1 + b.1) + a.1 = -b.1 by ring, show -b.1 + -a.1 = -(a.1 + b.1) by ring]
  ring

theorem tm_tm (e : RingAut W) (t : Int × W) : tm e (tm e t) = t := by
  refine Prod.ext (neg_neg _) ?_
  show iterAut e e.symm (- -t.1) (iterAut e e.symm (-t.1) t.2) = t.2
  rw [ia, ia, zc, show - -t.1 + -t.1 = (0 : ℤ) by ring, zpow_zero]
  rfl

theorem mm_one_left (e : RingAut W) (p : W) (t : Int × W) : mm e p (0, 1) t = t := by
  refine Prod.ext (zero_add _) ?_
  show p ^ dOverlap 0 t.1 * 1 * iterAut e e.symm 0 t.2 = t.2
  rw [ov_zero_left, pow_zero, one_mul, one_mul, iterAut_zero]

theorem mm_one_right (e : RingAut W) (p : W) (t : Int × W) : mm e p t (0, 1) = t := by
  refine Prod.ext (add_zero _) ?_
  show p ^ dOverlap t.1 0 * t.2 * iterAut e e.symm t.1 1 = t.2
  rw [ov_zero_right, pow_zero, one_mul, ia, map_one, mul_one]

/-! Lists -/

theorem dCoeff_cons (t : Int × W) (l : RawD W) (k : ℤ) :
    dCoeff (t :: l) k = (if t.1 = k then t.2 else 0) + dCoeff l k := by
  cases t
  rfl

theorem dCoeff_append (x y : RawD W) (k : ℤ) :
    dCoeff (x ++ y) k = dCoeff x k + dCoeff y k := by
  induction x with
  | nil =>
    show dCoeff y k = 0 + dCoeff y k
    rw [zero_add]
  | cons t x ih => rw [List.cons_append, dCoeff_cons, dCoeff_cons, ih, add_assoc]

theorem dMul_cons (e : RingAut W) (p : W) (a : Int × W) (x y : RawD W) :
    dMul e e.symm p (a :: x) y = y.map (mm e p a) ++ dMul e e.symm p x y := by
  rw [dMul_eq, dMul_eq, List.flatMap_cons]

theorem dMul_append_left (e : RingAut W) (p : W) (x x' y : RawD W) :
    dMul e e.symm p (x ++ x') y = dMul e e.symm p x y ++ dMul e e.symm p x' y := by
  rw [dMul_eq, dMul_eq, dMul_eq, List.flatMap_append]

theorem dMul_map_left (e : RingAut W) (p : W) (hp : e p = p) (a : Int × W) (y z : RawD W) :
    dMul e e.symm p (y.map (mm e p a)) z = (dMul e e.symm p y z).map (mm e p a) := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [List.map_cons, dMul_cons, dMul_cons, List.map_append, ih, List.map_map]
    congr 1
    exact List.map_congr_left (fun c _ => mm_assoc e p hp a b c)

theorem dMul_assoc (e : RingAut W) (p : W) (hp : e p = p) (x y z : RawD W) :
    dMul e e.symm p (dMul e e.symm p x y) z = dMul e e.symm p x (dMul e e.symm p y z) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [dMul_cons e p a x y, dMul_append_left, dMul_map_left e p hp, ih,
      dMul_cons e p a x (dMul e e.symm p y z)]

theorem dMul_one_left (e : RingAut W) (p : W) (x : RawD W) :
    dMul e e.symm p (dOne W) x = x := by
  show dMul e e.symm p [(0, 1)] x = x
  rw [dMul_cons]
  show x.map (mm e p (0, 1)) ++ [] = x
  rw [List.append_nil]
  conv_rhs => rw [← List.map_id x]
  exact List.map_congr_left (fun t _ => mm_one_left e p t)

theorem dMul_one_right (e : RingAut W) (p : W) (x : RawD W) :
    dMul e e.symm p x (dOne W) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [dMul_cons, ih]
    show mm e p a (0, 1) :: x = a :: x
    rw [mm_one_right]

theorem dMul_add (e : RingAut W) (p : W) (x y z : RawD W) :
    DEq (dMul e e.symm p x (dAdd y z)) (dAdd (dMul e e.symm p x y) (dMul e e.symm p x z)) := by
  intro k
  induction x with
  | nil => rfl
  | cons a x ih =>
    have ih' : dCoeff (dMul e e.symm p x (y ++ z)) k
        = dCoeff (dMul e e.symm p x y) k + dCoeff (dMul e e.symm p x z) k :=
      ih.trans (dCoeff_append _ _ k)
    show dCoeff (dMul e e.symm p (a :: x) (y ++ z)) k
      = dCoeff (dMul e e.symm p (a :: x) y ++ dMul e e.symm p (a :: x) z) k
    rw [dMul_cons, dMul_cons, dMul_cons, List.map_append]
    simp only [dCoeff_append]
    rw [ih']
    ring

theorem dMul_nil_right (e : RingAut W) (p : W) (y : RawD W) : dMul e e.symm p y [] = [] := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [dMul_cons, ih]
    rfl

theorem coeff_mul_cons_right (e : RingAut W) (p : W) (y : RawD W) (c : Int × W) (x : RawD W)
    (k : ℤ) :
    dCoeff (dMul e e.symm p y (c :: x)) k
      = dCoeff (y.map (fun b => mm e p b c)) k + dCoeff (dMul e e.symm p y x) k := by
  induction y with
  | nil =>
    show (0 : W) = 0 + 0
    rw [add_zero]
  | cons b y ih =>
    rw [dMul_cons, dMul_cons, List.map_cons, List.map_cons, List.cons_append, dCoeff_cons,
      dCoeff_cons, dCoeff_append, dCoeff_append, ih]
    ring

theorem tau_mul (e : RingAut W) (p : W) (hp : e p = p) (x y : RawD W) :
    DEq (dTau e e.symm (dMul e e.symm p x y))
      (dMul e e.symm p (dTau e e.symm y) (dTau e e.symm x)) := by
  intro k
  induction x with
  | nil =>
    show (0 : W) = dCoeff (dMul e e.symm p (dTau e e.symm y) []) k
    rw [dMul_nil_right]
    rfl
  | cons a x ih =>
    have h1 : (y.map (mm e p a)).map (tm e)
        = (dTau e e.symm y).map (fun b => mm e p b (tm e a)) := by
      rw [dTau_eq, List.map_map, List.map_map]
      exact List.map_congr_left (fun b _ => tau_mm e p hp a b)
    have h2 : dTau e e.symm (a :: x) = tm e a :: dTau e e.symm x := rfl
    rw [dMul_cons, h2, coeff_mul_cons_right, ← h1, ← ih, dTau_eq, dTau_eq, List.map_append,
      dCoeff_append]

theorem tau_tau (e : RingAut W) (x : RawD W) : dTau e e.symm (dTau e e.symm x) = x := by
  rw [dTau_eq, dTau_eq, List.map_map]
  conv_rhs => rw [← List.map_id x]
  exact List.map_congr_left (fun t _ => tm_tm e t)

end ring

section mat
open Matrix
variable {W : Type} [CommRing W]

theorem finSum_eq (n : ℕ) (g : ℕ → W) : finSum n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => exact (Finset.sum_range_zero g).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem applySemi_eq {h : ℕ} (τ : W → W) (M : Fin h → Fin h → W) (v : Fin h → W) (i : Fin h) :
    applySemi τ M v i = ∑ j : Fin h, M i j * τ (v j) := by
  show finSum h (fun j => if hj : j < h then M i ⟨j, hj⟩ * τ (v ⟨j, hj⟩) else 0) = _
  rw [finSum_eq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => by simp)

theorem stdPairing_eq {h : ℕ} (u v : Fin h → W) : stdPairing u v = ∑ i : Fin h, u i * v i := by
  show finSum h (fun i => if hi : i < h then u ⟨i, hi⟩ * v ⟨i, hi⟩ else 0) = _
  rw [finSum_eq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => by simp)

theorem as_mulVec {h : ℕ} (τ : W → W) (M : Matrix (Fin h) (Fin h) W) (v : Fin h → W) :
    applySemi τ M v = Matrix.mulVec M (fun j => τ (v j)) := by
  funext i
  exact applySemi_eq τ M v i

theorem semi_comp1 {h : ℕ} (e : RingAut W) (A B : Matrix (Fin h) (Fin h) W) (v : Fin h → W) :
    applySemi e A (applySemi e.symm B v) = Matrix.mulVec (A * B.map e) v := by
  rw [as_mulVec, as_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem semi_comp2 {h : ℕ} (e : RingAut W) (A B : Matrix (Fin h) (Fin h) W) (v : Fin h → W) :
    applySemi e.symm A (applySemi e B v) = Matrix.mulVec (A * B.map e.symm) v := by
  rw [as_mulVec, as_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem smul_one_mulVec {h : ℕ} (p : W) (v : Fin h → W) :
    Matrix.mulVec (p • (1 : Matrix (Fin h) (Fin h) W)) v = fun i => p * v i := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem isD_iff {h : ℕ} (e : RingAut W) (p : W) (F V : Matrix (Fin h) (Fin h) W) :
    IsDieudonneMat e e.symm p F V ↔
      (F * V.map e = p • (1 : Matrix (Fin h) (Fin h) W)) ∧ (V * F.map e.symm = p • 1) := by
  unfold IsDieudonneMat
  simp only [semi_comp1, semi_comp2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Matrix.mulVec_injective (funext fun v => (h1 v).trans (smul_one_mulVec p v).symm),
      Matrix.mulVec_injective (funext fun v => (h2 v).trans (smul_one_mulVec p v).symm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun v => by rw [h1, smul_one_mulVec], fun v => by rw [h2, smul_one_mulVec]⟩

theorem dual_isD {h : ℕ} (e : RingAut W) (p : W) (F V : Matrix (Fin h) (Fin h) W)
    (hD : IsDieudonneMat e e.symm p F V) :
    IsDieudonneMat e e.symm p (dualFMat e V) (dualVMat e.symm F) := by
  obtain ⟨h1, h2⟩ := (isD_iff e p F V).mp hD
  have a1 : dualFMat (⇑e) V = (V.map e)ᵀ := rfl
  have a2 : dualVMat (⇑e.symm) F = (F.map e.symm)ᵀ := rfl
  have b1 : ((F.map e.symm)ᵀ).map e = Fᵀ := by
    ext i j
    simp
  have b2 : ((V.map e)ᵀ).map e.symm = Vᵀ := by
    ext i j
    simp
  rw [a1, a2]
  refine (isD_iff e p _ _).mpr ?_
  rw [b1, b2, ← Matrix.transpose_mul, ← Matrix.transpose_mul, h1, h2]
  simp

theorem adj1 {h : ℕ} (e : RingAut W) (V : Fin h → Fin h → W) (u v : Fin h → W) :
    stdPairing (applySemi e (dualFMat e V) u) v
      = e (stdPairing u (applySemi e.symm V v)) := by
  simp only [stdPairing_eq, applySemi_eq, dualFMat, map_sum, map_mul,
    RingEquiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem adj2 {h : ℕ} (e : RingAut W) (F : Fin h → Fin h → W) (u v : Fin h → W) :
    stdPairing (applySemi e.symm (dualVMat e.symm F) u) v
      = e.symm (stdPairing u (applySemi e F v)) := by
  simp only [stdPairing_eq, applySemi_eq, dualVMat, map_sum, map_mul,
    RingEquiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

/-! The module action -/

theorem dAct_cons {h : ℕ} (σ σInv : W → W) (F V : Fin h → Fin h → W) (t : Int × W)
    (x : RawD W) (v : Fin h → W) :
    dAct σ σInv F V (t :: x) v
      = fun i => t.2 * iterOp σ σInv F V t.1 v i + dAct σ σInv F V x v i := by
  cases t
  rfl

theorem dAct_sum {h : ℕ} (σ σInv : W → W) (F V : Fin h → Fin h → W) (x : RawD W)
    (S : Finset ℤ) (hS : ∀ t ∈ x, t.1 ∈ S) (v : Fin h → W) (i : Fin h) :
    dAct σ σInv F V x v i = ∑ k ∈ S, dCoeff x k * iterOp σ σInv F V k v i := by
  induction x with
  | nil => simp [dAct, dCoeff]
  | cons t x ih =>
    rw [dAct_cons]
    simp only [dCoeff_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (hS t (List.mem_cons.mpr (Or.inl rfl))),
      ih (fun t' ht' => hS t' (List.mem_cons.mpr (Or.inr ht')))]

theorem dAct_congr {h : ℕ} (σ σInv : W → W) (F V : Fin h → Fin h → W) (x y : RawD W)
    (hxy : DEq x y) (v : Fin h → W) : dAct σ σInv F V x v = dAct σ σInv F V y v := by
  funext i
  rw [dAct_sum σ σInv F V x ((x.map Prod.fst).toFinset ∪ (y.map Prod.fst).toFinset)
      (fun t ht => Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) ht))),
    dAct_sum σ σInv F V y ((x.map Prod.fst).toFinset ∪ (y.map Prod.fst).toFinset)
      (fun t ht => Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) ht)))]
  exact Finset.sum_congr rfl (fun k _ => by rw [hxy k])

theorem iterOp_eq {h : ℕ} (σ σInv : W → W) (F V : Fin h → Fin h → W) (k : ℤ)
    (v : Fin h → W) :
    iterOp σ σInv F V k v
      = (applySemi σ F)^[k.toNat] ((applySemi σInv V)^[(-k).toNat] v) := by
  cases k with
  | ofNat n =>
    have h1 : (Int.ofNat n).toNat = n := rfl
    have h2 : (-(Int.ofNat n)).toNat = 0 := by cases n <;> rfl
    show Nat.repeat (applySemi σ F) n v = _
    rw [rep_eq, h1, h2]
    rfl
  | negSucc n =>
    have h1 : (Int.negSucc n).toNat = 0 := rfl
    have h2 : (-(Int.negSucc n)).toNat = n + 1 := rfl
    show Nat.repeat (applySemi σInv V) (n + 1) v = _
    rw [rep_eq, h1, h2]
    rfl

theorem op_smul {h : ℕ} (g : RingAut W) (M : Fin h → Fin h → W) (c : W) (w : Fin h → W) :
    applySemi g M (c • w) = g c • applySemi g M w := by
  funext i
  simp only [applySemi_eq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem op_add {h : ℕ} (g : RingAut W) (M : Fin h → Fin h → W) (u w : Fin h → W) :
    applySemi g M (u + w) = applySemi g M u + applySemi g M w := by
  funext i
  simp only [applySemi_eq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem op_zero {h : ℕ} (g : RingAut W) (M : Fin h → Fin h → W) :
    applySemi g M (0 : Fin h → W) = 0 := by
  funext i
  simp [applySemi_eq]

theorem it_smul {h : ℕ} (g : RingAut W) (M : Fin h → Fin h → W) (n : ℕ) (c : W)
    (w : Fin h → W) :
    (applySemi g M)^[n] (c • w) = (g ^ n) c • (applySemi g M)^[n] w := by
  induction n with
  | zero =>
    rw [pow_zero]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n (c • w), Function.iterate_succ_apply' _ n w, ih,
      op_smul, pow_succ']
    rfl

theorem it_add {h : ℕ} (g : RingAut W) (M : Fin h → Fin h → W) (n : ℕ) (u w : Fin h → W) :
    (applySemi g M)^[n] (u + w) = (applySemi g M)^[n] u + (applySemi g M)^[n] w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n (u + w), Function.iterate_succ_apply' _ n u,
      Function.iterate_succ_apply' _ n w, ih, op_add]

theorem it_zero {h : ℕ} (g : RingAut W) (M : Fin h → Fin h → W) (n : ℕ) :
    (applySemi g M)^[n] (0 : Fin h → W) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply' _ n 0, ih, op_zero]

theorem c1 {X : Type} [MulAction W X] (p : W) (A B : X → X)
    (hAB : ∀ v, A (B v) = p • v) (hAp : ∀ (n : ℕ) (w : X), A^[n] (p • w) = p • A^[n] w) :
    ∀ (i j : ℕ) (v : X), A^[i] (B^[j] v) = p ^ (min i j) • A^[i - j] (B^[j - i] v) := by
  intro i
  induction i with
  | zero =>
    intro j v
    simp
  | succ i ih =>
    intro j v
    cases j with
    | zero => simp
    | succ j =>
      rw [Function.iterate_succ_apply A i (B^[j + 1] v), Function.iterate_succ_apply' B j v,
        hAB, hAp, ih, Nat.add_sub_add_right, Nat.add_sub_add_right, Nat.add_min_add_right,
        pow_succ', mul_smul]

theorem T_comp {h : ℕ} (e : RingAut W) (p : W) (hp : e p = p) (F V : Fin h → Fin h → W)
    (hD : IsDieudonneMat e e.symm p F V) (m n : ℤ) (v : Fin h → W) :
    iterOp e e.symm F V m (iterOp e e.symm F V n v)
      = p ^ dOverlap m n • iterOp e e.symm F V (m + n) v := by
  have hAB : ∀ v : Fin h → W, applySemi e F (applySemi e.symm V v) = p • v := hD.1
  have hBA : ∀ v : Fin h → W, applySemi e.symm V (applySemi e F v) = p • v := hD.2
  have hc : Function.Commute (applySemi e F) (applySemi e.symm V) :=
    fun v => (hAB v).trans (hBA v).symm
  have hAp : ∀ (k : ℕ) (w : Fin h → W),
      (applySemi e F)^[k] (p • w) = p • (applySemi e F)^[k] w := by
    intro k w
    rw [it_smul, ← zpow_natCast, fixp e p hp]
  have e1 : min (m.toNat + n.toNat) ((-m).toNat + (-n).toNat) = dOverlap m n := by
    unfold dOverlap
    omega
  have e2 : m.toNat + n.toNat - ((-m).toNat + (-n).toNat) = (m + n).toNat := by omega
  have e3 : (-m).toNat + (-n).toNat - (m.toNat + n.toNat) = (-(m + n)).toNat := by omega
  rw [iterOp_eq, iterOp_eq, iterOp_eq]
  calc (applySemi e F)^[m.toNat] ((applySemi e.symm V)^[(-m).toNat]
          ((applySemi e F)^[n.toNat] ((applySemi e.symm V)^[(-n).toNat] v)))
      = (applySemi e F)^[m.toNat] ((applySemi e F)^[n.toNat]
          ((applySemi e.symm V)^[(-m).toNat] ((applySemi e.symm V)^[(-n).toNat] v))) := by
        rw [(hc.iterate_iterate n.toNat (-m).toNat) ((applySemi e.symm V)^[(-n).toNat] v)]
    _ = (applySemi e F)^[m.toNat + n.toNat]
          ((applySemi e.symm V)^[(-m).toNat + (-n).toNat] v) := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply]
    _ = p ^ (min (m.toNat + n.toNat) ((-m).toNat + (-n).toNat))
          • (applySemi e F)^[m.toNat + n.toNat - ((-m).toNat + (-n).toNat)]
            ((applySemi e.symm V)^[(-m).toNat + (-n).toNat - (m.toNat + n.toNat)] v) :=
        c1 p _ _ hAB hAp _ _ v
    _ = p ^ dOverlap m n • (applySemi e F)^[(m + n).toNat]
          ((applySemi e.symm V)^[(-(m + n)).toNat] v) := by rw [e1, e2, e3]

theorem T_smul {h : ℕ} (e : RingAut W) (F V : Fin h → Fin h → W) (k : ℤ) (c : W)
    (w : Fin h → W) :
    iterOp e e.symm F V k (c • w) = (e ^ k) c • iterOp e e.symm F V k w := by
  have h1 : ((e.symm : RingAut W) ^ (-k).toNat) c = (e ^ (-((-k).toNat : ℤ))) c := by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    rfl
  rw [iterOp_eq, iterOp_eq, it_smul, it_smul, h1, ← zpow_natCast, zc,
    show (k.toNat : ℤ) + -((-k).toNat : ℤ) = k by omega]

theorem T_add {h : ℕ} (e : RingAut W) (F V : Fin h → Fin h → W) (k : ℤ) (u w : Fin h → W) :
    iterOp e e.symm F V k (u + w) = iterOp e e.symm F V k u + iterOp e e.symm F V k w := by
  rw [iterOp_eq, iterOp_eq, iterOp_eq, it_add, it_add]

theorem T_zero {h : ℕ} (e : RingAut W) (F V : Fin h → Fin h → W) (k : ℤ) :
    iterOp e e.symm F V k (0 : Fin h → W) = 0 := by
  rw [iterOp_eq, it_zero, it_zero]

theorem dAct_append {h : ℕ} (σ σInv : W → W) (F V : Fin h → Fin h → W) (x y : RawD W)
    (v : Fin h → W) :
    dAct σ σInv F V (x ++ y) v = dAct σ σInv F V x v + dAct σ σInv F V y v := by
  induction x with
  | nil =>
    funext i
    show dAct σ σInv F V y v i = 0 + dAct σ σInv F V y v i
    rw [zero_add]
  | cons t x ih =>
    rw [List.cons_append, dAct_cons, dAct_cons, ih]
    funext i
    simp only [Pi.add_apply]
    ring

theorem dAct_map_mm {h : ℕ} (e : RingAut W) (p : W) (hp : e p = p) (F V : Fin h → Fin h → W)
    (hD : IsDieudonneMat e e.symm p F V) (a : Int × W) (y : RawD W) (v : Fin h → W) :
    dAct e e.symm F V (y.map (mm e p a)) v
      = a.2 • iterOp e e.symm F V a.1 (dAct e e.symm F V y v) := by
  induction y with
  | nil =>
    show (0 : Fin h → W) = a.2 • iterOp e e.symm F V a.1 (0 : Fin h → W)
    rw [T_zero, smul_zero]
  | cons b y ih =>
    have hb : dAct e e.symm F V (b :: y) v
        = b.2 • iterOp e e.symm F V b.1 v + dAct e e.symm F V y v := by
      rw [dAct_cons]
      rfl
    rw [List.map_cons, dAct_cons, ih, hb, T_add, T_smul, T_comp e p hp F V hD]
    funext i
    simp only [mm, ia, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem dAct_mul {h : ℕ} (e : RingAut W) (p : W) (hp : e p = p) (F V : Fin h → Fin h → W)
    (hD : IsDieudonneMat e e.symm p F V) (x y : RawD W) (v : Fin h → W) :
    dAct e e.symm F V (dMul e e.symm p x y) v
      = dAct e e.symm F V x (dAct e e.symm F V y v) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [dMul_cons, dAct_append, dAct_map_mm e p hp F V hD, ih, dAct_cons]
    rfl

/-! Honda modules -/

def piF (h i : ℕ) : ℕ := if i = 0 then h - 1 else i - 1
def piV (h i : ℕ) : ℕ := if i + 1 = h then 0 else i + 1

theorem sum_fin_val {h : ℕ} (n : ℕ) (hn : n < h) (g : Fin h → W) :
    ∑ j : Fin h, (if j.val = n then g j else 0) = g ⟨n, hn⟩ := by
  rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin h)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h'
    exact hb (Fin.ext h')
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem hondaF_eq (p : W) (h : ℕ) (i j : Fin h) :
    hondaFMat p h i j
      = if j.val = piF h i.val then (if i.val = 0 then p else 1) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold hondaFMat piF
  split_ifs <;> first | rfl | (exfalso; omega)

theorem hondaV_eq (p : W) (h : ℕ) (i j : Fin h) :
    hondaVMat p h i j
      = if j.val = piV h i.val then (if i.val + 1 = h then 1 else p) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold hondaVMat piV
  split_ifs <;> first | rfl | (exfalso; omega)

theorem honda_isD (e : RingAut W) (p : W) (hp : e p = p) (h : ℕ) (hh : 1 ≤ h) :
    IsDieudonneMat e e.symm p (hondaFMat p h) (hondaVMat p h) := by
  have hps : e.symm p = p := by rw [RingEquiv.symm_apply_eq, hp]
  have mV : (Matrix.of (hondaVMat p h)).map e = Matrix.of (hondaVMat p h) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, hondaVMat]
    split_ifs <;> simp [hp]
  have mF : (Matrix.of (hondaFMat p h)).map e.symm = Matrix.of (hondaFMat p h) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, hondaFMat]
    split_ifs <;> simp [hps]
  refine (isD_iff e p (Matrix.of (hondaFMat p h)) (Matrix.of (hondaVMat p h))).mpr ?_
  rw [mV, mF]
  constructor
  · ext i k
    have hi := i.isLt
    have hk := k.isLt
    have hlt : piF h i.val < h := by
      unfold piF
      split_ifs <;> omega
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, hondaF_eq, ite_mul, zero_mul]
    rw [sum_fin_val _ hlt]
    simp only [Matrix.smul_apply, Matrix.one_apply, hondaVMat, piF, Fin.ext_iff, smul_eq_mul]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · ext i k
    have hi := i.isLt
    have hk := k.isLt
    have hlt : piV h i.val < h := by
      unfold piV
      split_ifs <;> omega
    have hpv : (i.val + 1 = h ∧ piV h i.val = 0) ∨ (i.val + 1 ≠ h ∧ piV h i.val = i.val + 1) := by
      unfold piV
      split_ifs with hc
      · exact Or.inl ⟨hc, rfl⟩
      · exact Or.inr ⟨hc, rfl⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, hondaV_eq, ite_mul, zero_mul]
    rw [sum_fin_val _ hlt]
    simp only [Matrix.smul_apply, Matrix.one_apply, hondaFMat, piV, Fin.ext_iff, smul_eq_mul]
    split_ifs <;> first | ring1 | (exfalso; omega) | (exfalso; tauto)

theorem honda2 (e : RingAut W) (p : W) (hp : e p = p) :
    ∃ Φ : (Fin 2 → W) → (Fin 2 → W),
      (∀ u, Φ (Φ u) = u) ∧
      (∀ a u v i, Φ (fun j => a * u j + v j) i = a * Φ u i + Φ v i) ∧
      (∀ u, Φ (applySemi e (dualFMat e (hondaVMat p 2)) u)
        = applySemi e (hondaFMat p 2) (Φ u)) ∧
      (∀ u, Φ (applySemi e.symm (dualVMat e.symm (hondaFMat p 2)) u)
        = applySemi e.symm (hondaVMat p 2) (Φ u)) := by
  have hps : e.symm p = p := by rw [RingEquiv.symm_apply_eq, hp]
  refine ⟨fun u i => if i = 0 then u 1 else u 0, ?_, ?_, ?_, ?_⟩
  · intro u
    funext i
    fin_cases i <;> simp
  · intro a u v i
    fin_cases i <;> simp
  · intro u
    funext i
    fin_cases i <;>
      simp [applySemi_eq, Fin.sum_univ_two, dualFMat, hondaVMat, hondaFMat, hp]
  · intro u
    funext i
    fin_cases i <;>
      simp [applySemi_eq, Fin.sum_univ_two, dualVMat, hondaVMat, hondaFMat, hps]

theorem height1 (e : RingAut W) (p : W) (hnu : ¬ ∃ q : W, p * q = 1) :
    ¬ ∃ Φ Ψ : (Fin 1 → W) → (Fin 1 → W),
      (∀ u, Φ (Ψ u) = u) ∧
      (∀ a u i, Φ (fun j => a * u j) i = a * Φ u i) ∧
      (∀ u, Φ (applySemi e (hondaFMat p 1) u)
        = applySemi e (dualFMat e (hondaVMat p 1)) (Φ u)) := by
  rintro ⟨Φ, Ψ, h1, h2, h3⟩
  have hΦ : ∀ w : Fin 1 → W, Φ w 0 = w 0 * Φ (fun _ => 1) 0 := by
    intro w
    have hw : w = fun _ => w 0 * 1 := by
      funext j
      rw [mul_one, Subsingleton.elim j 0]
    exact (congrArg (fun f => Φ f 0) hw).trans (h2 (w 0) (fun _ => 1) 0)
  have hL : applySemi e (hondaFMat p 1) (fun _ => (1 : W)) 0 = p := by
    rw [applySemi_eq, Fin.sum_univ_one]
    simp [hondaFMat]
  have hR : applySemi e (dualFMat e (hondaVMat p 1)) (Φ (fun _ => 1)) 0
      = e (Φ (fun _ => 1) 0) := by
    rw [applySemi_eq, Fin.sum_univ_one]
    simp [hondaVMat, dualFMat]
  have key : p * Φ (fun _ => 1) 0 = e (Φ (fun _ => 1) 0) := by
    have h := congrFun (h3 (fun _ => 1)) 0
    rw [hΦ, hL, hR] at h
    exact h
  have hu : Ψ (fun _ => 1) 0 * Φ (fun _ => 1) 0 = 1 := by
    have h := congrFun (h1 (fun _ => 1)) 0
    rw [hΦ] at h
    exact h
  apply hnu
  refine ⟨Φ (fun _ => 1) 0 * e (Ψ (fun _ => 1) 0), ?_⟩
  rw [← mul_assoc, key, ← map_mul, mul_comm, hu, map_one]

end mat

theorem part4c :
    ∃ (W : Type) (_ : CommRing W) (σ σInv : W → W) (p a : W),
      σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      (∀ x, σ (σInv x) = x) ∧ (∀ x, σInv (σ x) = x) ∧ σ p = p ∧
      (¬ ∃ q : W, p * q = 1) ∧
      ¬ DEq (dMul σ σInv p (dF W) (dScalar a)) (dMul σ σInv p (dScalar a) (dF W)) := by
  refine ⟨ℤ × ℤ, inferInstance, Prod.swap, Prod.swap, 0, (1, 0), rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    simp at hq
  · intro h
    have h1 := h 1
    simp [dMul, dF, dScalar, dCoeff, iterAut_zero, iterAut_one] at h1


end OMA.P_mo_230262

/-- Package sigma as a ring automorphism so iterAut is a zpow; monomial products are then
associative on the nose, the list laws follow coefficientwise, the module clauses reduce to
matrix identities and iterate bookkeeping, and the witnesses are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_230262.main := by
  refine ⟨OMA.P_mo_230262.part1, ?_, ?_⟩
  · intro W _ σ σInv p _ _ hadd hmul h5 h6 hp
    obtain ⟨e, he1, he2⟩ : ∃ e : RingAut W, ⇑e = σ ∧ ⇑e.symm = σInv :=
      ⟨⟨⟨σ, σInv, h6, h5⟩, hmul, hadd⟩, rfl, rfl⟩
    subst he1 he2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z k
      rw [OMA.P_mo_230262.dMul_assoc e p hp]
    · intro x
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [OMA.P_mo_230262.dMul_one_left]
      · rw [OMA.P_mo_230262.dMul_one_right]
    · exact OMA.P_mo_230262.dMul_add e p
    · intro x y z k
      show OMA.S_mo_230262.dCoeff (OMA.S_mo_230262.dMul e e.symm p (x ++ y) z) k = _
      rw [OMA.P_mo_230262.dMul_append_left]
      rfl
    · intro a k
      simp [OMA.S_mo_230262.dMul, OMA.S_mo_230262.dF, OMA.S_mo_230262.dScalar,
        OMA.S_mo_230262.dCoeff, OMA.P_mo_230262.iterAut_zero, OMA.P_mo_230262.iterAut_one]
    · intro a k
      simp [OMA.S_mo_230262.dMul, OMA.S_mo_230262.dV, OMA.S_mo_230262.dScalar,
        OMA.S_mo_230262.dCoeff, OMA.P_mo_230262.iterAut_zero, OMA.P_mo_230262.iterAut_neg_one]
    · intro k
      simp [OMA.S_mo_230262.dMul, OMA.S_mo_230262.dF, OMA.S_mo_230262.dV,
        OMA.S_mo_230262.dScalar, OMA.S_mo_230262.dCoeff, OMA.P_mo_230262.iterAut_one,
        OMA.P_mo_230262.ov_one_neg]
    · intro k
      simp [OMA.S_mo_230262.dMul, OMA.S_mo_230262.dF, OMA.S_mo_230262.dV,
        OMA.S_mo_230262.dScalar, OMA.S_mo_230262.dCoeff, OMA.P_mo_230262.iterAut_neg_one,
        OMA.P_mo_230262.ov_neg_one]
    · intro x k
      rw [OMA.P_mo_230262.tau_tau]
    · intro x y k
      show OMA.S_mo_230262.dCoeff (List.map _ (x ++ y)) k = _
      rw [List.map_append]
      rfl
    · exact OMA.P_mo_230262.tau_mul e p hp
    · intro a k
      simp [OMA.S_mo_230262.dTau, OMA.S_mo_230262.dScalar, OMA.S_mo_230262.dCoeff,
        OMA.P_mo_230262.iterAut_zero]
    · intro k
      simp [OMA.S_mo_230262.dTau, OMA.S_mo_230262.dF, OMA.S_mo_230262.dV,
        OMA.S_mo_230262.dCoeff, OMA.P_mo_230262.iterAut_neg_one]
    · intro k
      simp [OMA.S_mo_230262.dTau, OMA.S_mo_230262.dF, OMA.S_mo_230262.dV,
        OMA.S_mo_230262.dCoeff, OMA.P_mo_230262.iterAut_one]
    · intro h Fm Vm hD
      refine ⟨OMA.P_mo_230262.dual_isD e p Fm Vm hD, ?_, ?_, OMA.P_mo_230262.adj1 e Vm,
        OMA.P_mo_230262.adj2 e Fm, ?_, fun v => rfl, ?_,
        OMA.P_mo_230262.dAct_mul e p hp Fm Vm hD⟩
      · funext i j
        simp [OMA.S_mo_230262.dualFMat, OMA.S_mo_230262.dualVMat]
      · funext i j
        simp [OMA.S_mo_230262.dualFMat, OMA.S_mo_230262.dualVMat]
      · exact fun x y hxy v => OMA.P_mo_230262.dAct_congr _ _ Fm Vm x y hxy v
      · intro v
        funext i
        show 1 * v i + 0 = v i
        ring
    · exact fun h hh => OMA.P_mo_230262.honda_isD e p hp h hh
    · exact OMA.P_mo_230262.honda2 e p hp
    · exact fun hnu => OMA.P_mo_230262.height1 e p hnu
  · exact OMA.P_mo_230262.part4c
