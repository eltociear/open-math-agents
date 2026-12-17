import OMAStatements.S_mo_369136
import Mathlib

namespace OMA.P_mo_369136
open OMA.S_mo_369136

theorem natFact_eq : ∀ k, natFact k = k.factorial
  | 0 => rfl
  | k + 1 => by rw [natFact, natFact_eq k, Nat.factorial_succ]

theorem lv_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) : legVal p k = k / p + legVal p (k / p) := by
  rw [legVal]; simp [hp, hk]

theorem lv_zero (p : ℕ) : legVal p 0 = 0 := by rw [legVal]; simp

theorem ds_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) : digitSum p k = k % p + digitSum p (k / p) := by
  rw [digitSum]; simp [hp, hk]

theorem ds_zero (p : ℕ) : digitSum p 0 = 0 := by rw [digitSum]; simp

theorem legendre (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : (p - 1) * legVal p k + digitSum p k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [lv_zero, ds_zero]
    have hq : k / p < k := Nat.div_lt_self hk (by omega)
    have h1 := ih _ hq
    have hdm := Nat.div_add_mod k p
    rw [lv_pos hp hk, ds_pos hp hk]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 ⊢
    generalize k / (p' + 1) = q at h1 hdm ⊢
    generalize k % (p' + 1) = r at h1 hdm ⊢
    nlinarith [h1, hdm]

theorem ds_one (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : 0 < k) : 1 ≤ digitSum p k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [ds_pos hp hk]
    by_cases hr : k % p = 0
    · have hdm := Nat.div_add_mod k p
      have hq : 0 < k / p := by
        apply Nat.pos_of_ne_zero; intro h; rw [h, hr] at hdm; simp at hdm; omega
      have := ih (k / p) (Nat.div_lt_self hk (by omega)) hq
      omega
    · omega

theorem fact_mul (p : ℕ) (hp : 1 ≤ p) : ∀ q, p ^ q * q.factorial ∣ (p * q).factorial
  | 0 => by simp
  | q + 1 => by
    have ih := fact_mul p hp q
    have h1 : (p * q).factorial * (p * q + p) ∣ (p * (q + 1)).factorial := by
      have e : p * (q + 1) = (p * q + p - 1) + 1 := by rw [mul_add, mul_one]; omega
      rw [e, Nat.factorial_succ, show p * q + p - 1 + 1 = p * q + p by omega, mul_comm]
      exact mul_dvd_mul_left (p * q + p) (Nat.factorial_dvd_factorial (by omega : p * q ≤ p * q + p - 1))
    calc p ^ (q + 1) * (q + 1).factorial = (p ^ q * q.factorial) * (p * q + p) := by
          rw [Nat.factorial_succ, pow_succ]; ring
      _ ∣ (p * q).factorial * (p * q + p) := mul_dvd_mul_right ih _
      _ ∣ _ := h1

theorem lv_dvd (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : p ^ legVal p k ∣ k.factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [lv_zero]
    rw [lv_pos hp hk, pow_add]
    have hq : k / p < k := Nat.div_lt_self hk (by omega)
    calc p ^ (k / p) * p ^ legVal p (k / p) ∣ p ^ (k / p) * (k / p).factorial :=
          mul_dvd_mul_left _ (ih _ hq)
      _ ∣ (p * (k / p)).factorial := fact_mul p (by omega) _
      _ ∣ k.factorial := Nat.factorial_dvd_factorial (Nat.mul_div_le k p)

theorem lv_bound (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : 0 < k) : (p - 1) * legVal p k + 1 ≤ k := by
  have := legendre p hp k
  have := ds_one p hp k hk
  omega

theorem lv2 : ∀ r, legVal 2 (2 ^ r) = 2 ^ r - 1
  | 0 => by rw [lv_pos le_rfl (by norm_num)]; simp [lv_zero]
  | r + 1 => by
    rw [lv_pos le_rfl (by positivity), pow_succ, Nat.mul_div_cancel _ (by norm_num), lv2 r]
    have := Nat.one_le_two_pow (n := r)
    omega

theorem matMul_go {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (i : Fin m)
    (j : Fin n) : ∀ t, matMul.go A B i j t =
      ∑ s ∈ Finset.range t, (if h : s < k then A i ⟨s, h⟩ * B ⟨s, h⟩ j else 0)
  | 0 => by simp [matMul.go]
  | t + 1 => by
    rw [Finset.sum_range_succ, ← matMul_go A B i j t]
    by_cases h : t < k <;> simp [matMul.go, h]

theorem matMul_eq {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (i : Fin m)
    (j : Fin n) : matMul A B i j = ∑ t : Fin k, A i t * B t j := by
  unfold matMul
  rw [matMul_go, ← Fin.sum_univ_eq_sum_range
    (fun s => if h : s < k then A i ⟨s, h⟩ * B ⟨s, h⟩ j else 0) k]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [t.isLt]

theorem matVec_eq {m k : ℕ} (A : Fin m → Fin k → ℤ) (v : Fin k → ℤ) (i : Fin m) :
    matVec A v i = ∑ t : Fin k, A i t * v t := by
  unfold matVec; rw [matMul_eq]

theorem mm_dvd {m k n : ℕ} (M d0 : ℤ) (hM : M ∣ d0 * d0) (P : Fin m → Fin k → ℤ)
    (Q : Fin k → Fin n → ℤ) (hP : matInIdeal d0 P) (hQ : matInIdeal d0 Q) (i : Fin m)
    (j : Fin n) : M ∣ matMul P Q i j := by
  rw [matMul_eq]
  exact Finset.dvd_sum fun t _ => dvd_trans hM (mul_dvd_mul (hP i t) (hQ t j))

theorem idem (d c : ℕ) (M d0 : ℤ) (E : BlockLift d c) (hM : M ∣ d0 * d0) (hE : E.inIdeal d0) :
    (E.isIdempotentMod M ↔
          matModEq M E.X (fun _ _ => 0) ∧ matModEq M E.Z (fun _ _ => 0)) := by
  obtain ⟨hX, hY, hA, hZ⟩ := hE
  have k1 : ∀ i j, M ∣ (2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j) ↔
      M ∣ E.X i j := by
    intro i j
    rw [show 2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j =
      E.X i j + (matMul E.X E.X i j + matMul E.Y E.A i j) by ring]
    exact dvd_add_left (dvd_add (mm_dvd M d0 hM _ _ hX hX i j) (mm_dvd M d0 hM _ _ hY hA i j))
  have k2 : ∀ i j, M ∣ (E.Y i j + matMul E.X E.Y i j + matMul E.Y E.Z i j - E.Y i j) := by
    intro i j
    rw [show E.Y i j + matMul E.X E.Y i j + matMul E.Y E.Z i j - E.Y i j =
      matMul E.X E.Y i j + matMul E.Y E.Z i j by ring]
    exact dvd_add (mm_dvd M d0 hM _ _ hX hY i j) (mm_dvd M d0 hM _ _ hY hZ i j)
  have k3 : ∀ i j, M ∣ (E.A i j + matMul E.A E.X i j + matMul E.Z E.A i j - E.A i j) := by
    intro i j
    rw [show E.A i j + matMul E.A E.X i j + matMul E.Z E.A i j - E.A i j =
      matMul E.A E.X i j + matMul E.Z E.A i j by ring]
    exact dvd_add (mm_dvd M d0 hM _ _ hA hX i j) (mm_dvd M d0 hM _ _ hZ hA i j)
  have k4 : ∀ i j, M ∣ (matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j) ↔ M ∣ E.Z i j := by
    intro i j
    rw [sub_eq_add_neg, dvd_add_right (dvd_add (mm_dvd M d0 hM _ _ hA hY i j)
      (mm_dvd M d0 hM _ _ hZ hZ i j)), dvd_neg]
  unfold BlockLift.isIdempotentMod matModEq
  simp only [sub_zero]
  constructor
  · rintro ⟨h1, -, -, h4⟩
    exact ⟨fun i j => (k1 i j).mp (h1 i j), fun i j => (k4 i j).mp (h4 i j)⟩
  · rintro ⟨h1, h4⟩
    exact ⟨fun i j => (k1 i j).mpr (h1 i j), k2, k3, fun i j => (k4 i j).mpr (h4 i j)⟩

theorem graph (d c : ℕ) (M d0 : ℤ) (A B : Fin c → Fin d → ℤ) (Y : Fin d → Fin c → ℤ)
    (hM : M ∣ d0 * d0) (hA : matInIdeal d0 A) (hY : matInIdeal d0 Y) :
        (∀ (u : Fin d → ℤ) (v : Fin c → ℤ) (i : Fin c),
          M ∣ (matVec A u i - matVec A (fun j => u j + matVec Y v j) i)) ∧
        ((∀ (u : Fin d → ℤ) (i : Fin c), M ∣ (matVec A u i - matVec B u i)) ↔
          matModEq M A B) := by
  refine ⟨fun u v i => ?_, ⟨fun h i j => ?_, fun h u i => ?_⟩⟩
  · rw [matVec_eq, matVec_eq]
    rw [show ∑ t : Fin d, A i t * u t - ∑ t : Fin d, A i t * (u t + matVec Y v t) =
      -(∑ t : Fin d, A i t * matVec Y v t) by
        simp only [mul_add, Finset.sum_add_distrib]; ring]
    rw [dvd_neg]
    refine Finset.dvd_sum fun t _ => dvd_trans hM (mul_dvd_mul (hA i t) ?_)
    rw [matVec_eq]
    exact Finset.dvd_sum fun s _ => Dvd.dvd.mul_right (hY t s) _
  · have := h (fun t => if t = j then 1 else 0) i
    simp only [matVec_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    exact this
  · rw [matVec_eq, matVec_eq, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun t _ => by rw [← sub_mul]; exact Dvd.dvd.mul_right (h i t) _

end OMA.P_mo_369136

open OMA.P_mo_369136 OMA.S_mo_369136 in
/-- Legendre's identity by strong induction on base-p digits, p^q q! | (pq)!, the PD bounds from
(p-1)·v + s = k, and square-zero matrix algebra via Finset sums for the block-lift statements. -/
theorem OMA.solution : type_of% @OMA.S_mo_369136.main := by
  refine ⟨fun p k hp => ⟨legendre p hp k, by rw [natFact_eq]; exact lv_dvd p hp k,
      fun hk => ds_one p hp k hk⟩, ?_, ⟨lv2, ?_⟩, fun d c M d0 E hM hE => idem d c M d0 E hM hE,
    fun d c M d0 A B Y hM hA hY => graph d c M d0 A B Y hM hA hY,
    fun c A B => funext fun i => funext fun j => j.elim0,
    fun d A B => funext fun i => i.elim0⟩
  · intro p n hpn
    have hp : 2 ≤ p := by omega
    have hn : 1 ≤ n := by omega
    have hb : ∀ k, 0 < k → (p - 1) * legVal p k + 1 ≤ k := lv_bound p hp
    have hkk : ∀ k, k ≤ n * k := fun k => Nat.le_mul_of_pos_left k (by omega)
    refine ⟨fun k => ?_, fun m => ⟨2 * m + 1, fun k hk => ?_⟩⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [lv_zero]
      have := hb k hk
      have : legVal p k ≤ (p - 1) * legVal p k := Nat.le_mul_of_pos_left _ (by omega)
      have := hkk k
      omega
    · have h1 := hb k (by omega)
      rcases hpn with ⟨hp3, _⟩ | ⟨rfl, hn2⟩
      · have : 2 * legVal p k ≤ (p - 1) * legVal p k := Nat.mul_le_mul_right _ (by omega)
        have := hkk k
        omega
      · have : 2 * k ≤ n * k := Nat.mul_le_mul_right _ hn2
        omega
  · rintro m hm ⟨K, hK⟩
    have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
    have := hK (2 ^ K) hK2.le
    rw [lv2] at this
    have := Nat.one_le_two_pow (n := K)
    omega
