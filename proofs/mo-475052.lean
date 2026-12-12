import OMAStatements.S_mo_475052
import Mathlib

namespace OMA.P_mo_475052
open OMA.S_mo_475052

theorem foldl_sum (f : ℕ → ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

theorem p1eval (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    poly1Eval d a t = ∑ i ∈ Finset.range (d + 1), a i * t ^ i := by
  unfold poly1Eval
  exact foldl_sum (fun i => a i * t ^ i) (d + 1)

theorem p2eval (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    poly2Eval d c x y =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c i j * x ^ i * y ^ j := by
  unfold poly2Eval
  rw [foldl_sum (fun i => (List.range (d + 1)).foldl (fun acc' j => acc' + c i j * x ^ i * y ^ j) 0)]
  apply Finset.sum_congr rfl
  intro i _
  exact foldl_sum (fun j => c i j * x ^ i * y ^ j) (d + 1)

theorem ax_x (d : ℕ) (c : ℕ → ℕ → ℝ) (t : ℝ) :
    poly2Eval d c t 0 = ∑ i ∈ Finset.range (d + 1), c i 0 * t ^ i := by
  rw [p2eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

theorem ax_y (d : ℕ) (c : ℕ → ℕ → ℝ) (t : ℝ) :
    poly2Eval d c 0 t = ∑ j ∈ Finset.range (d + 1), c 0 j * t ^ j := by
  rw [p2eval, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [zero_pow hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

theorem sum0 (d : ℕ) (a : ℕ → ℝ) : ∑ i ∈ Finset.range (d + 1), a i * (0 : ℝ) ^ i = a 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [zero_pow hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

theorem at0 (d : ℕ) (c : ℕ → ℕ → ℝ) : poly2Eval d c 0 0 = c 0 0 := by
  rw [ax_x, sum0]

theorem contX (d : ℕ) (c : ℕ → ℕ → ℝ) : Continuous fun t => poly2Eval d c t 0 := by
  have h : (fun t => poly2Eval d c t 0) = fun t => ∑ i ∈ Finset.range (d + 1), c i 0 * t ^ i :=
    funext (ax_x d c)
  rw [h]
  exact continuous_finsetSum _ (fun i _ => by fun_prop)

theorem contY (d : ℕ) (c : ℕ → ℕ → ℝ) : Continuous fun t => poly2Eval d c 0 t := by
  have h : (fun t => poly2Eval d c 0 t) = fun t => ∑ j ∈ Finset.range (d + 1), c 0 j * t ^ j :=
    funext (ax_y d c)
  rw [h]
  exact continuous_finsetSum _ (fun i _ => by fun_prop)

theorem psi_fact (d : ℕ) (a : ℕ → ℝ) (h0 : a 0 = 0) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ∑ i ∈ Finset.range (d + 1), a i * t ^ i = t * ψ t) ∧
      ψ 0 = if 0 < d then a 1 else 0 := by
  refine ⟨fun t => ∑ i ∈ Finset.range d, a (i + 1) * t ^ i,
    continuous_finsetSum _ (fun i _ => by fun_prop), ?_, ?_⟩
  · intro t
    rw [Finset.sum_range_succ', h0, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · cases d with
    | zero => simp
    | succ d => simp only [sum0, Nat.succ_pos, if_true]

theorem axisX (d : ℕ) (c : ℕ → ℕ → ℝ) (h0 : c 0 0 = 0) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, poly2Eval d c t 0 = t * ψ t) ∧
      ψ 0 = poly2Eval d (poly2DerivX d c) 0 0 := by
  obtain ⟨ψ, h1, h2, h3⟩ := psi_fact d (fun i => c i 0) h0
  refine ⟨ψ, h1, fun t => by rw [ax_x]; exact h2 t, ?_⟩
  rw [h3, at0]
  simp [poly2DerivX]

theorem axisY (d : ℕ) (c : ℕ → ℕ → ℝ) (h0 : c 0 0 = 0) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, poly2Eval d c 0 t = t * ψ t) ∧
      ψ 0 = poly2Eval d (poly2DerivY d c) 0 0 := by
  obtain ⟨ψ, h1, h2, h3⟩ := psi_fact d (fun j => c 0 j) h0
  refine ⟨ψ, h1, fun t => by rw [ax_y]; exact h2 t, ?_⟩
  rw [h3, at0]
  simp [poly2DerivY]

theorem cont_zero (h : ℝ → ℝ) (hc : Continuous h) (hz : ∀ t, t ≠ 0 → h t = 0) : h 0 = 0 := by
  have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
  have key : h = fun _ => (0 : ℝ) :=
    Continuous.ext_on hd hc continuous_const (fun t ht => hz t ht)
  exact congrFun key 0

theorem lin_axis (P Q ψ1 ψ2 : ℝ → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (h1 : Continuous ψ1) (h2 : Continuous ψ2) (α β γ δ : ℝ)
    (h : ∀ t, P t * (α * t) + Q t * (β * t) = γ * (t * ψ1 t) + δ * (t * ψ2 t)) :
    P 0 * α + Q 0 * β = γ * ψ1 0 + δ * ψ2 0 := by
  have hc : Continuous fun t => P t * α + Q t * β - γ * ψ1 t - δ * ψ2 t := by fun_prop
  have h0 : P 0 * α + Q 0 * β - γ * ψ1 0 - δ * ψ2 0 = 0 :=
    cont_zero _ hc (fun t ht => by
      have h3 := h t
      have h4 : t * (P t * α + Q t * β - γ * ψ1 t - δ * ψ2 t) = 0 := by linear_combination h3
      exact (mul_eq_zero.mp h4).resolve_left ht)
  linarith

theorem p1a (a b c : ℝ) (d : ℕ) (p : ℕ → ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let E : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + poly1Eval d p z.2, b * z.2 + c)
    let Einv : ℝ × ℝ → ℝ × ℝ := fun w =>
      (a⁻¹ * (w.1 - poly1Eval d p (b⁻¹ * (w.2 - c))), b⁻¹ * (w.2 - c))
    (∀ z, Einv (E z) = z) ∧ (∀ w, E (Einv w) = w) ∧ a * b ≠ 0 := by
  intro E Einv
  refine ⟨fun z => ?_, fun w => ?_, mul_ne_zero ha hb⟩
  · have hb2 : b⁻¹ * (b * z.2 + c - c) = z.2 := by
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hb]
    show (a⁻¹ * (a * z.1 + poly1Eval d p z.2 - poly1Eval d p (b⁻¹ * (b * z.2 + c - c))),
      b⁻¹ * (b * z.2 + c - c)) = z
    rw [hb2, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  · show (a * (a⁻¹ * (w.1 - poly1Eval d p (b⁻¹ * (w.2 - c)))) +
      poly1Eval d p (b⁻¹ * (w.2 - c)), b * (b⁻¹ * (w.2 - c)) + c) = w
    rw [mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ hb, sub_add_cancel, sub_add_cancel]

theorem p1b (a b c d e f : ℝ) (hΔ : a * d - b * c ≠ 0) :
    let Δ := a * d - b * c
    let A : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + b * z.2 + e, c * z.1 + d * z.2 + f)
    let Ainv : ℝ × ℝ → ℝ × ℝ := fun w =>
      ((d * (w.1 - e) - b * (w.2 - f)) / Δ, (-c * (w.1 - e) + a * (w.2 - f)) / Δ)
    (∀ z, Ainv (A z) = z) ∧ (∀ w, A (Ainv w) = w) := by
  intro Δ A Ainv
  refine ⟨fun z => ?_, fun w => ?_⟩
  · apply Prod.ext
    · show (d * (a * z.1 + b * z.2 + e - e) - b * (c * z.1 + d * z.2 + f - f)) / (a * d - b * c)
        = z.1
      rw [div_eq_iff hΔ]
      ring
    · show (-c * (a * z.1 + b * z.2 + e - e) + a * (c * z.1 + d * z.2 + f - f)) / (a * d - b * c)
        = z.2
      rw [div_eq_iff hΔ]
      ring
  · apply Prod.ext
    · show a * ((d * (w.1 - e) - b * (w.2 - f)) / (a * d - b * c)) +
        b * ((-c * (w.1 - e) + a * (w.2 - f)) / (a * d - b * c)) + e = w.1
      have h1 : a * ((d * (w.1 - e) - b * (w.2 - f)) / (a * d - b * c)) +
          b * ((-c * (w.1 - e) + a * (w.2 - f)) / (a * d - b * c)) =
          (a * (d * (w.1 - e) - b * (w.2 - f)) + b * (-c * (w.1 - e) + a * (w.2 - f))) /
            (a * d - b * c) := by ring
      rw [h1, ← eq_sub_iff_add_eq, div_eq_iff hΔ]
      ring
    · show c * ((d * (w.1 - e) - b * (w.2 - f)) / (a * d - b * c)) +
        d * ((-c * (w.1 - e) + a * (w.2 - f)) / (a * d - b * c)) + f = w.2
      have h1 : c * ((d * (w.1 - e) - b * (w.2 - f)) / (a * d - b * c)) +
          d * ((-c * (w.1 - e) + a * (w.2 - f)) / (a * d - b * c)) =
          (c * (d * (w.1 - e) - b * (w.2 - f)) + d * (-c * (w.1 - e) + a * (w.2 - f))) /
            (a * d - b * c) := by ring
      rw [h1, ← eq_sub_iff_add_eq, div_eq_iff hΔ]
      ring

theorem p1c (d : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    let p := fun i => -(poly1Antideriv q i)
    1 * poly1Eval d q y + poly1Eval d (poly1Deriv p) y = 0 := by
  intro p
  have hp : poly1Deriv p = fun i => - q i := by
    funext i
    have h1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    show ((i + 1 : ℕ) : ℝ) * -(poly1Antideriv q (i + 1)) = - q i
    unfold poly1Antideriv
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    field_simp
  rw [hp, p1eval, p1eval, one_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  ring

theorem p2 (d : ℕ) (cF cG : ℕ → ℕ → ℝ) (v11 v12 v21 v22 w11 w12 w21 w22 : ℝ)
    (h : isPolyConjugate d cF cG (linVF v11 v12 v21 v22) (linVF w11 w12 w21 w22))
    (h0F : poly2Eval d cF 0 0 = 0) (h0G : poly2Eval d cG 0 0 = 0) :
    v11 + v22 = w11 + w22 ∧ v11 * v22 - v12 * v21 = w11 * w22 - w12 * w21 := by
  obtain ⟨hJ, hC⟩ := h
  have hF0 : cF 0 0 = 0 := by rw [← at0 d cF]; exact h0F
  have hG0 : cG 0 0 = 0 := by rw [← at0 d cG]; exact h0G
  obtain ⟨ψF, cψF, eψF, zψF⟩ := axisX d cF hF0
  obtain ⟨ψG, cψG, eψG, zψG⟩ := axisX d cG hG0
  obtain ⟨φF, cφF, eφF, zφF⟩ := axisY d cF hF0
  obtain ⟨φG, cφG, eφG, zφG⟩ := axisY d cG hG0
  have e11 := lin_axis (fun t => poly2Eval d (poly2DerivX d cF) t 0)
    (fun t => poly2Eval d (poly2DerivY d cF) t 0) ψF ψG (contX _ _) (contX _ _) cψF cψG
    v11 v21 w11 w12 (fun t => by
      have h3 := hC t 0
      dsimp only [linVF] at h3
      obtain ⟨h3, -⟩ := h3
      rw [eψF t, eψG t] at h3
      linear_combination h3)
  have e21 := lin_axis (fun t => poly2Eval d (poly2DerivX d cG) t 0)
    (fun t => poly2Eval d (poly2DerivY d cG) t 0) ψF ψG (contX _ _) (contX _ _) cψF cψG
    v11 v21 w21 w22 (fun t => by
      have h3 := hC t 0
      dsimp only [linVF] at h3
      obtain ⟨-, h3⟩ := h3
      rw [eψF t, eψG t] at h3
      linear_combination h3)
  have e12 := lin_axis (fun t => poly2Eval d (poly2DerivX d cF) 0 t)
    (fun t => poly2Eval d (poly2DerivY d cF) 0 t) φF φG (contY _ _) (contY _ _) cφF cφG
    v12 v22 w11 w12 (fun t => by
      have h3 := hC 0 t
      dsimp only [linVF] at h3
      obtain ⟨h3, -⟩ := h3
      rw [eφF t, eφG t] at h3
      linear_combination h3)
  have e22 := lin_axis (fun t => poly2Eval d (poly2DerivX d cG) 0 t)
    (fun t => poly2Eval d (poly2DerivY d cG) 0 t) φF φG (contY _ _) (contY _ _) cφF cφG
    v12 v22 w21 w22 (fun t => by
      have h3 := hC 0 t
      dsimp only [linVF] at h3
      obtain ⟨-, h3⟩ := h3
      rw [eφF t, eφG t] at h3
      linear_combination h3)
  simp only [zψF, zψG, zφF, zφG] at e11 e21 e12 e22
  have hdet := hJ 0 0
  obtain ⟨a, ha⟩ : ∃ a, poly2Eval d (poly2DerivX d cF) 0 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, poly2Eval d (poly2DerivY d cF) 0 0 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, poly2Eval d (poly2DerivX d cG) 0 0 = c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, poly2Eval d (poly2DerivY d cG) 0 0 = e := ⟨_, rfl⟩
  rw [ha, hb, hc, he] at hdet
  simp only [ha, hb, hc, he] at e11 e21 e12 e22
  constructor
  · have h5 : (a * e - b * c) * (v11 + v22) = (a * e - b * c) * (w11 + w22) := by
      linear_combination e * e11 - c * e12 - b * e21 + a * e22
    exact mul_left_cancel₀ hdet h5
  · have h5 : (a * e - b * c) * (v11 * v22 - v12 * v21) =
        (a * e - b * c) * (w11 * w22 - w12 * w21) := by
      linear_combination e11 * (c * v12 + e * v22) + (w11 * a + w12 * c) * e22 -
        e12 * (c * v11 + e * v21) - (w11 * b + w12 * e) * e21
    exact mul_left_cancel₀ hdet h5

theorem p3b (d : ℕ) (cF cG : ℕ → ℕ → ℝ) :
    ¬ isPolyConjugate d cF cG (linVF 0 (-1) 1 0) (linVF 1 0 0 (-1)) := by
  intro h
  have h3 := h.2 0 0
  dsimp only [linVF] at h3
  obtain ⟨h31, h32⟩ := h3
  have hF : poly2Eval d cF 0 0 = 0 := by linear_combination (-1 : ℝ) * h31
  have hG : poly2Eval d cG 0 0 = 0 := by linear_combination h32
  obtain ⟨-, hdet⟩ := p2 d cF cG 0 (-1) 1 0 1 0 0 (-1) h hF hG
  norm_num at hdet

theorem p3c (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (hne : lam ≠ mu) (d : ℕ)
    (cF cG : ℕ → ℕ → ℝ) :
    ¬ isPolyConjugate d cF cG (linVF 0 (-lam) lam 0) (linVF 0 (-mu) mu 0) := by
  intro h
  have h3 := h.2 0 0
  dsimp only [linVF] at h3
  obtain ⟨h31, h32⟩ := h3
  have hG' : mu * poly2Eval d cG 0 0 = 0 := by linear_combination h31
  have hF' : mu * poly2Eval d cF 0 0 = 0 := by linear_combination (-1 : ℝ) * h32
  have hF := (mul_eq_zero.mp hF').resolve_left hm.ne'
  have hG := (mul_eq_zero.mp hG').resolve_left hm.ne'
  obtain ⟨-, hdet⟩ := p2 d cF cG 0 (-lam) lam 0 0 (-mu) mu 0 h hF hG
  have h5 : (lam - mu) * (lam + mu) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact hne (sub_eq_zero.mp h6)
  · linarith

theorem p4 (d : ℕ) (hd : 1 ≤ d) :
    (∀ x y : ℝ,
      ((2 * d : ℕ) * x ^ (2 * d - 1)) * (hamVF d (x, y)).1 +
        ((2 * d : ℕ) * y ^ (2 * d - 1)) * (hamVF d (x, y)).2 = 0) ∧
    (∀ x y : ℝ, x ^ (2 * d) ≤ hamPoly d (x, y) ∧ y ^ (2 * d) ≤ hamPoly d (x, y)) ∧
    (∀ x y : ℝ, hamVF d (x, y) = (0, 0) ↔ x = 0 ∧ y = 0) := by
  have hk : 2 * d - 1 ≠ 0 := by omega
  have c1 : ((2 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · dsimp only [hamVF]
    ring
  · have hx := Even.pow_nonneg (even_two_mul d) x
    have hy := Even.pow_nonneg (even_two_mul d) y
    dsimp only [hamPoly]
    exact ⟨by linarith, by linarith⟩
  · dsimp only [hamVF]
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hy := (pow_eq_zero_iff hk).mp ((mul_eq_zero.mp h1).resolve_left c1)
      have hx := (pow_eq_zero_iff hk).mp ((mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left c1)
      exact ⟨hx, hy⟩
    · rintro ⟨rfl, rfl⟩
      simp [zero_pow hk]

theorem p5 (d₁ d₂ : ℕ) (h1 : 1 ≤ d₁) (h12 : d₁ < d₂) (D : ℕ) (cF cG : ℕ → ℕ → ℝ) :
    ¬ isPolyConjugate D cF cG (hamVF d₁) (hamVF d₂) := by
  intro h
  obtain ⟨hJ, hC⟩ := h
  have hk1 : 2 * d₁ - 1 ≠ 0 := by omega
  have hk2 : 2 * d₂ - 1 ≠ 0 := by omega
  have c1 : ((2 * d₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have c2 : ((2 * d₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨e, he, he1⟩ : ∃ e : ℕ, 2 * d₂ - 1 = (2 * d₁ - 1) + e ∧ e ≠ 0 :=
    ⟨2 * (d₂ - d₁), by omega, by omega⟩
  have h3 := hC 0 0
  dsimp only [hamVF] at h3
  obtain ⟨h31, h32⟩ := h3
  rw [zero_pow hk1] at h31 h32
  have hG0' : ((2 * d₂ : ℕ) : ℝ) * poly2Eval D cG 0 0 ^ (2 * d₂ - 1) = 0 := by
    linear_combination (-1 : ℝ) * h31
  have hF0' : ((2 * d₂ : ℕ) : ℝ) * poly2Eval D cF 0 0 ^ (2 * d₂ - 1) = 0 := by
    linear_combination h32
  have hG0 : cG 0 0 = 0 := by
    rw [← at0 D cG]
    exact (pow_eq_zero_iff hk2).mp ((mul_eq_zero.mp hG0').resolve_left c2)
  have hF0 : cF 0 0 = 0 := by
    rw [← at0 D cF]
    exact (pow_eq_zero_iff hk2).mp ((mul_eq_zero.mp hF0').resolve_left c2)
  obtain ⟨ψF, cψF, eψF, -⟩ := axisX D cF hF0
  obtain ⟨ψG, cψG, eψG, -⟩ := axisX D cG hG0
  have cFy := contX D (poly2DerivY D cF)
  have cGy := contX D (poly2DerivY D cG)
  have key : ∀ t : ℝ,
      t ^ (2 * d₁ - 1) * (poly2Eval D (poly2DerivY D cF) t 0 * (-((2 * d₁ : ℕ) : ℝ)) -
        ((2 * d₂ : ℕ) : ℝ) * t ^ e * ψG t ^ (2 * d₁ - 1 + e)) = 0 ∧
      t ^ (2 * d₁ - 1) * (poly2Eval D (poly2DerivY D cG) t 0 * (-((2 * d₁ : ℕ) : ℝ)) +
        ((2 * d₂ : ℕ) : ℝ) * t ^ e * ψF t ^ (2 * d₁ - 1 + e)) = 0 := by
    intro t
    have h4 := hC t 0
    dsimp only [hamVF] at h4
    obtain ⟨h41, h42⟩ := h4
    rw [zero_pow hk1, eψG t, he] at h41
    rw [zero_pow hk1, eψF t, he] at h42
    exact ⟨by linear_combination h41, by linear_combination h42⟩
  have hA : poly2Eval D (poly2DerivY D cF) 0 0 * (-((2 * d₁ : ℕ) : ℝ)) -
      ((2 * d₂ : ℕ) : ℝ) * (0 : ℝ) ^ e * ψG 0 ^ (2 * d₁ - 1 + e) = 0 :=
    cont_zero (fun t => poly2Eval D (poly2DerivY D cF) t 0 * (-((2 * d₁ : ℕ) : ℝ)) -
        ((2 * d₂ : ℕ) : ℝ) * t ^ e * ψG t ^ (2 * d₁ - 1 + e)) (by fun_prop)
      (fun t ht => (mul_eq_zero.mp (key t).1).resolve_left (pow_ne_zero _ ht))
  have hB : poly2Eval D (poly2DerivY D cG) 0 0 * (-((2 * d₁ : ℕ) : ℝ)) +
      ((2 * d₂ : ℕ) : ℝ) * (0 : ℝ) ^ e * ψF 0 ^ (2 * d₁ - 1 + e) = 0 :=
    cont_zero (fun t => poly2Eval D (poly2DerivY D cG) t 0 * (-((2 * d₁ : ℕ) : ℝ)) +
        ((2 * d₂ : ℕ) : ℝ) * t ^ e * ψF t ^ (2 * d₁ - 1 + e)) (by fun_prop)
      (fun t ht => (mul_eq_zero.mp (key t).2).resolve_left (pow_ne_zero _ ht))
  rw [zero_pow he1, mul_zero, zero_mul] at hA hB
  have hFy : poly2Eval D (poly2DerivY D cF) 0 0 = 0 := by
    have h6 : poly2Eval D (poly2DerivY D cF) 0 0 * (-((2 * d₁ : ℕ) : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp h6).resolve_right (neg_ne_zero.mpr c1)
  have hGy : poly2Eval D (poly2DerivY D cG) 0 0 = 0 := by
    have h6 : poly2Eval D (poly2DerivY D cG) 0 0 * (-((2 * d₁ : ℕ) : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp h6).resolve_right (neg_ne_zero.mpr c1)
  exact hJ 0 0 (by rw [hFy, hGy]; ring)

end OMA.P_mo_475052

open OMA.S_mo_475052 OMA.P_mo_475052 in
/-- The elementary parts are direct algebra; for the conjugacy invariants restrict the conjugacy identity to the coordinate axes, factor out a power of the parameter from the polynomial maps vanishing at the origin, and pass to the limit by continuity to get similarity of the linear parts (or a vanishing Jacobian for the Hamiltonian family). -/
theorem OMA.solution : type_of% @OMA.S_mo_475052.main :=
  ⟨⟨fun a b c d p ha hb => p1a a b c d p ha hb, fun a b c d e f h => p1b a b c d e f h,
      fun d q y => p1c d q y⟩,
    p2, ⟨fun x y => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, p3b, p3c⟩, p4, p5⟩
