import OMAStatements.S_mo_69772
import Mathlib

/-! Type A: the product of linear factors has a double root iff two `a i` coincide.
Type D: with `P z = ∏ (z + a_i^2)` and `c = ∏ a_i` one has `z Q = P - c^2` and
`Q + z Q' = P'`; the singular equations force `P z = P' z = 0`, i.e. a double root. -/

namespace OMA.Sol69772
open OMA.S_mo_69772 Polynomial Finset

def QQ {R : Type} [CommRing R] {N : ℕ} (b : Fin N → R) (z : R) : R :=
  (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
    (fun s => z ^ (s.card - 1) * (Finset.univ.filter (fun i => i ∉ s)).prod (fun i => b i))

def dQ {R : Type} [CommRing R] {N : ℕ} (b : Fin N → R) (z : R) : R :=
  (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
    (fun s => ((s.card - 1 : ℕ) : R) * z ^ (s.card - 2) *
      (Finset.univ.filter (fun i => i ∉ s)).prod (fun i => b i))

def Pd {R : Type} [CommRing R] {N : ℕ} (b : Fin N → R) (z : R) : R :=
  ∑ k, ∏ l ∈ Finset.univ.erase k, (z + b l)

lemma QD_eq {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    Q_D a z = QQ (fun i => a i ^ 2) z := rfl

lemma dQD_eq {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    dQ_D_dz a z = dQ (fun i => a i ^ 2) z := rfl

lemma filter_not_mem {N : ℕ} (s : Finset (Fin N)) :
    (Finset.univ.filter (fun i => i ∉ s)) = Finset.univ \ s := by
  ext i; simp

lemma I1 {R : Type} [CommRing R] {N : ℕ} (b : Fin N → R) (z : R) :
    z * QQ b z = ∏ i, (z + b i) - ∏ i, b i := by
  rw [Finset.prod_add (fun _ => z) b Finset.univ]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.powerset)
    (fun s : Finset (Fin N) => s.Nonempty)]
  have h0 : (Finset.univ.powerset.filter (fun s : Finset (Fin N) => ¬ s.Nonempty)) = {∅} := by
    ext s; simp [Finset.not_nonempty_iff_eq_empty]
  rw [h0, Finset.sum_singleton]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_right]
  unfold QQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hne : s.Nonempty := (Finset.mem_filter.mp hs).2
  have hc : 1 ≤ s.card := Finset.card_pos.mpr hne
  rw [filter_not_mem, Finset.prod_const, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hc]

lemma eval_QQ {K : Type} [CommRing K] {N : ℕ} (b : Fin N → K) (z : K) :
    (QQ (fun i => C (b i)) (X : K[X])).eval z = QQ b z := by
  simp [QQ, eval_finset_sum, eval_prod]

lemma eval_dQ {K : Type} [CommRing K] {N : ℕ} (b : Fin N → K) (z : K) :
    (derivative (QQ (fun i => C (b i)) (X : K[X]))).eval z = dQ b z := by
  unfold QQ dQ
  rw [derivative_sum, eval_finset_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← map_prod C, derivative_mul, derivative_C, mul_zero, add_zero, derivative_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_natCast]
  rw [Nat.sub_sub]

lemma I2 {K : Type} [CommRing K] {N : ℕ} (b : Fin N → K) (z : K) :
    QQ b z + z * dQ b z = Pd b z := by
  have h := I1 (fun i => C (b i)) (X : K[X])
  have h2 := congrArg (fun p => (derivative p).eval z) h
  try dsimp only at h2
  rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, eval_QQ, eval_dQ,
    derivative_sub, ← map_prod C, derivative_C, sub_zero, derivative_prod_finset] at h2
  rw [h2]
  simp [Pd, eval_finset_sum, eval_prod]

/-- `P' (z) = 0` and `P z = 0` give a repeated `b`. -/
lemma double_root {K : Type} [CommRing K] [IsDomain K] {N : ℕ} (b : Fin N → K) (z : K)
    (hP : ∏ i, (z + b i) = 0) (hPd : Pd b z = 0) : ∃ i j : Fin N, i ≠ j ∧ b i = b j := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hP
  have : Pd b z = ∏ l ∈ Finset.univ.erase i, (z + b l) := by
    unfold Pd
    rw [Finset.sum_eq_single i]
    · intro k _ hk
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩) hi
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [this] at hPd
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.mp hPd
  refine ⟨i, l, (Finset.mem_erase.mp hl).1.symm, ?_⟩
  linear_combination hi - hl0

lemma two_mul_eq {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) {u : K}
    (h : 2 * u = 0) : u = 0 := (mul_eq_zero.mp h).resolve_left h2

lemma partA {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) (N : ℕ) (a : Fin N → K) :
        (∀ (σ : Equiv.Perm (Fin N)) (x₁ x₂ x₃ : K),
          W_A (a ∘ σ) x₁ x₂ x₃ = W_A a x₁ x₂ x₃) ∧
        (∀ (x₁ x₂ x₃ : K),
          W_A (fun _ : Fin N => (0 : K)) x₁ x₂ x₃ = x₁ ^ N + x₂ ^ 2 + x₃ ^ 2) ∧
        (IsSingular_A a ↔ ∃ i j : Fin N, i ≠ j ∧ a i = a j) ∧
        (∀ (m : K), IsSingular_F_A_fund a m ↔ ∃ i : Fin N, a i = m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ x₁ x₂ x₃
    unfold W_A
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i => x₁ - a i)]
  · intro x₁ x₂ x₃
    simp [W_A]
  · constructor
    · rintro ⟨x₁, x₂, x₃, hW, hd, hx₂, hx₃⟩
      have e2 := two_mul_eq h2 hx₂
      have e3 := two_mul_eq h2 hx₃
      subst e2 e3
      unfold W_A at hW
      simp at hW
      obtain ⟨i, hi⟩ := Finset.prod_eq_zero_iff.mp hW |>.imp (fun i h => h.2)
      have : dW_A_dx₁ a x₁ = ∏ j ∈ Finset.univ.erase i, (x₁ - a j) := by
        unfold dW_A_dx₁
        rw [Finset.sum_eq_single i]
        · intro k _ hk
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩) hi
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [this] at hd
      obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.mp hd
      refine ⟨i, l, (Finset.mem_erase.mp hl).1.symm, ?_⟩
      linear_combination hl0 - hi
    · rintro ⟨i, j, hij, h⟩
      refine ⟨a i, 0, 0, ?_, ?_, by simp, by simp⟩
      · unfold W_A
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      · unfold dW_A_dx₁
        refine Finset.sum_eq_zero (fun k _ => ?_)
        by_cases hk : k = i
        · subst hk
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
            (by rw [h, sub_self])
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩)
            (sub_self _)
  · intro m
    constructor
    · rintro ⟨x₁, x₂, x₃, t, hF, -, hx₂, hx₃, hX⟩
      have e2 := two_mul_eq h2 hx₂
      have e3 := two_mul_eq h2 hx₃
      subst e2 e3
      unfold X_A_fund at hX
      unfold F_A_fund W_A X_A_fund at hF
      rw [hX] at hF
      simp at hF
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hF
      exact ⟨i, by linear_combination hX - hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨m, 0, 0, -dW_A_dx₁ a m, ?_, by ring, by simp, by simp, by simp [X_A_fund]⟩
      unfold F_A_fund W_A X_A_fund
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_self,
        mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])

lemma partD {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) (N : ℕ) (hN : 2 ≤ N)
    (a : Fin N → K) :
        (∀ (σ : Equiv.Perm (Fin N)) (ε : Fin N → K),
          (∀ i : Fin N, ε i ^ 2 = 1) →
          Finset.univ.prod ε = 1 →
          ∀ (x y z : K),
            W_D (fun i => ε i * a (σ i)) x y z = W_D a x y z) ∧
        (∀ (x y z : K),
          W_D (fun _ : Fin N => (0 : K)) x y z = x ^ 2 + y ^ 2 * z - z ^ (N - 1)) ∧
        (IsSingular_D a ↔ ∃ i j : Fin N, i ≠ j ∧ a i ^ 2 = a j ^ 2) ∧
        (∀ (m : K), (∃ m_inv : K, m * m_inv = 1) →
          (IsSingular_F_D_vec a m ↔ ∃ i : Fin N, a i = m ∨ a i = -m)) := by
  set b : Fin N → K := fun i => a i ^ 2 with hb
  set c : K := ∏ i, a i with hc
  have hcb : ∏ i, b i = c ^ 2 := by rw [hc, ← Finset.prod_pow]
  have I1' : ∀ z, z * Q_D a z = ∏ i, (z + b i) - c ^ 2 := fun z => by
    rw [QD_eq, I1, hcb]
  have I2' : ∀ z, Q_D a z + z * dQ_D_dz a z = Pd b z := fun z => by
    rw [QD_eq, dQD_eq, I2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ ε hε hεp x y z
    have hsq : (fun i => (ε i * a (σ i)) ^ 2) = fun i => b (σ i) := by
      funext i; rw [mul_pow, hε, one_mul]
    have hQ : Q_D (fun i => ε i * a (σ i)) z = Q_D a z := by
      show QQ (fun i => (ε i * a (σ i)) ^ 2) z = QQ b z
      rw [hsq]
      have hp1 := I1 (fun i => C (b (σ i))) (X : K[X])
      have hp2 := I1 (fun i => C (b i)) (X : K[X])
      rw [Equiv.prod_comp σ (fun i => (X : K[X]) + C (b i)),
        Equiv.prod_comp σ (fun i => C (b i)), ← hp2] at hp1
      have := mul_left_cancel₀ X_ne_zero hp1
      simpa [eval_QQ] using congrArg (eval z) this
    have hprod : ∏ i, ε i * a (σ i) = ∏ i, a i := by
      rw [Finset.prod_mul_distrib, hεp, one_mul, Equiv.prod_comp σ a]
    unfold W_D
    rw [hQ, hprod]
  · intro x y z
    have hQ : Q_D (fun _ : Fin N => (0 : K)) z = z ^ (N - 1) := by
      show QQ (fun _ : Fin N => (0 : K) ^ 2) z = _
      have e : (fun _ : Fin N => (0 : K) ^ 2) = fun _ => (0 : K) := by funext; ring
      rw [e]
      have hp := I1 (fun _ : Fin N => C (0 : K)) (X : K[X])
      have e1 : ∏ _i : Fin N, ((X : K[X]) + C 0) - ∏ _i : Fin N, (C (0 : K)) =
          X * X ^ (N - 1) := by
        simp only [map_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          zero_pow (show N ≠ 0 by omega), sub_zero]
        rw [← pow_succ']; congr 1; omega
      rw [e1] at hp
      have := mul_left_cancel₀ X_ne_zero hp
      have h3 := congrArg (eval z) this
      rw [eval_QQ] at h3
      simpa using h3
    unfold W_D
    rw [hQ, Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl]
    ring
  · constructor
    · rintro ⟨x, y, z, hW, hx, hyz, hy⟩
      have ex := two_mul_eq h2 hx
      have eyz : y * z = c := by
        have : 2 * (y * z - c) = 0 := by simp only [hc] at hyz ⊢; linear_combination hyz
        linear_combination two_mul_eq h2 this
      have hQ : Q_D a z = y ^ 2 * z - 2 * y * c := by
        unfold W_D at hW; rw [ex, ← hc] at hW; linear_combination -hW
      have hP : ∏ i, (z + b i) = 0 := by
        linear_combination -(I1' z) + z * hQ + (y * z + c) * eyz - 2 * c * eyz
      have hPd : Pd b z = 0 := by
        rw [← I2' z]
        linear_combination hQ - z * hy + 2 * y * eyz
      obtain ⟨i, j, hij, h⟩ := double_root b z hP hPd
      exact ⟨i, j, hij, h⟩
    · rintro ⟨i, j, hij, h⟩
      -- `a j = ε a i` with `ε = ± 1`
      have hpm : a j = a i ∨ a j = -a i := by
        have : (a j - a i) * (a j + a i) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp this with h1 | h1
        · left; linear_combination h1
        · right; linear_combination h1
      obtain ⟨ε, hε, hεsq⟩ : ∃ ε : K, a j = ε * a i ∧ ε ^ 2 = 1 := by
        rcases hpm with h1 | h1
        · exact ⟨1, by rw [h1, one_mul], by ring⟩
        · exact ⟨-1, by rw [h1]; ring, by ring⟩
      set r : K := ∏ k ∈ (Finset.univ.erase i).erase j, a k with hr
      have hcr : c = a i * a j * r := by
        rw [hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        ring
      set z : K := -b i with hz
      have hPz : ∏ k, (z + b k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz]; ring)
      have hPdz : Pd b z = 0 := by
        unfold Pd
        refine Finset.sum_eq_zero (fun k _ => ?_)
        by_cases hk : k = i
        · subst hk
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
            (by rw [hz]; simp only [hb]; linear_combination -h)
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩)
            (by rw [hz]; ring)
      have eyz : (-(ε * r)) * z = c := by
        rw [hcr, hε, hz]; simp only [hb]; ring
      by_cases hz0 : z = 0
      · -- double root at zero: polynomial factorisation
        have hai : a i = 0 := by
          have : a i ^ 2 = 0 := by rw [hz] at hz0; simp only [hb] at hz0; linear_combination -hz0
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        have hbi : b i = 0 := by simp [hb, hai]
        have hbj : b j = 0 := by simp only [hb] at hbi ⊢; rw [← h]; exact hbi
        have hc0 : c = 0 := by rw [hcr, hai]; ring
        refine ⟨0, -(ε * r), z, ?_, by ring, ?_, ?_⟩
        · unfold W_D
          rw [← hc, hc0, hz0]
          have := I2' 0
          have hPd0 : Pd b 0 = 0 := by have := hPdz; rwa [hz0] at this
          rw [hPd0, zero_mul, add_zero] at this
          rw [this]; ring
        · rw [← hc, ← eyz]; ring
        · -- `Q = X * R` with `R(0) = r^2`
          rw [dQD_eq, hz0]
          set rest := (Finset.univ.erase i).erase j with hrest
          have hfac : ∏ k, ((X : K[X]) + C (b k)) = X ^ 2 * ∏ k ∈ rest, (X + C (b k)) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
              hbi, hbj]
            simp only [map_zero, add_zero]; ring
          have hp := I1 (fun k => C (b k)) (X : K[X])
          rw [hfac, ← map_prod C, hcb, hc0] at hp
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero,
            sub_zero] at hp
          rw [pow_two, mul_assoc] at hp
          have hq := mul_left_cancel₀ X_ne_zero hp
          have hd := congrArg (fun p => (derivative p).eval (0 : K)) hq
          try dsimp only at hd
          rw [eval_dQ] at hd
          rw [hd, derivative_mul, derivative_X, one_mul]
          simp only [eval_add, eval_mul, eval_X, zero_mul, add_zero, eval_prod, eval_C, zero_add]
          rw [hrest, hr]
          simp only [hb]
          rw [Finset.prod_pow, neg_sq, mul_pow, hεsq, one_mul]
          try simp [hrest]
      · refine ⟨0, -(ε * r), z, ?_, by ring, ?_, ?_⟩
        · unfold W_D
          rw [← hc]
          have h1 := I1' z
          have : z * ((0 : K) ^ 2 + (-(ε * r)) ^ 2 * z - Q_D a z - 2 * (-(ε * r)) * c) = 0 := by
            linear_combination (-(ε * r) * z + c) * eyz - h1 - hPz - 2 * c * eyz
          exact (mul_eq_zero.mp this).resolve_left hz0
        · rw [← hc, ← eyz]; ring
        · have h1 := I1' z
          have h2' := I2' z
          rw [hPdz] at h2'
          have : z ^ 2 * ((-(ε * r)) ^ 2 - dQ_D_dz a z) = 0 := by
            linear_combination (-(ε * r) * z + c) * eyz + h1 - z * h2' + hPz
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hz0)
  · rintro m ⟨minv, hm⟩
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hz0 : -m ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hm0)
    constructor
    · rintro ⟨x, y, z, t, hF, hx, hyz, hy, hX⟩
      have ex := two_mul_eq h2 hx
      have ez : z = -m ^ 2 := by unfold X_D_vec at hX; linear_combination hX
      have eyz : y * z = c := by
        have : 2 * (y * z - c) = 0 := by simp only [hc] at hyz ⊢; linear_combination hyz
        linear_combination two_mul_eq h2 this
      unfold F_D_vec W_D at hF
      rw [hX, ex, ← hc] at hF
      have hP : ∏ i, (z + b i) = 0 := by
        linear_combination -(I1' z) - z * hF + (y * z + c) * eyz - 2 * c * eyz
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hP
      rw [ez] at hi
      simp only [hb] at hi
      have : (a i - m) * (a i + m) = 0 := by linear_combination hi
      rcases mul_eq_zero.mp this with h1 | h1
      · exact ⟨i, Or.inl (by linear_combination h1)⟩
      · exact ⟨i, Or.inr (by linear_combination h1)⟩
    · rintro ⟨i, hi⟩
      set z : K := -m ^ 2 with hz
      set y : K := -c * minv ^ 2 with hy
      have eyz : y * z = c := by
        rw [hy, hz]; linear_combination (c * (m * minv + 1)) * hm
      have hPz : ∏ k, (z + b k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hz]; simp only [hb]
        rcases hi with h1 | h1 <;> rw [h1] <;> ring
      refine ⟨0, y, z, dQ_D_dz a z - y ^ 2, ?_, by ring, ?_, by ring, by simp [X_D_vec, hz]⟩
      · unfold F_D_vec W_D X_D_vec
        rw [← hc]
        have h1 := I1' z
        have : z * ((0 : K) ^ 2 + y ^ 2 * z - Q_D a z - 2 * y * c +
            (dQ_D_dz a z - y ^ 2) * (z + m ^ 2)) = 0 := by
          rw [hz]
          rw [hz] at h1 hPz eyz
          linear_combination (y * (-m ^ 2) + c) * eyz - h1 - hPz - 2 * c * eyz
        exact (mul_eq_zero.mp this).resolve_left hz0
      · rw [← hc, ← eyz]; ring

end OMA.Sol69772

theorem OMA.solution : type_of% @OMA.S_mo_69772.main := by
  intro K _ _ h2
  exact ⟨fun N a => OMA.Sol69772.partA h2 N a, fun N hN a => OMA.Sol69772.partD h2 N hN a⟩
