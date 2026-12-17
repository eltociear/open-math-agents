import OMAStatements.S_mo_268591
import Mathlib

namespace OMA.P_mo_268591
open OMA.S_mo_268591

theorem prime_of {p : Nat} (hp : IsPrimeNat p) : p.Prime := Nat.prime_def.mpr hp

def rawMul (M N : Mat2) : Mat2 :=
  (M.1 * N.1 + M.2.1 * N.2.2.1,
   M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1,
   M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

def ipow (X : Mat2) : Nat → Mat2
  | 0 => (1, 0, 0, 1)
  | k + 1 => rawMul X (ipow X k)

theorem mulmod (p : Nat) (M N : Mat2) :
    mat2Mul p (mat2Mod p M) (mat2Mod p N) = mat2Mul p M N := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨e, f, g, h⟩ := N
  simp only [mat2Mul, mat2Mod, Prod.mk.injEq]
  have m := fun x : ℤ => Int.mod_modEq x (p : ℤ)
  exact ⟨((m a).mul (m e)).add ((m b).mul (m g)), ((m a).mul (m f)).add ((m b).mul (m h)),
    ((m c).mul (m e)).add ((m d).mul (m g)), ((m c).mul (m f)).add ((m d).mul (m h))⟩

theorem pow_mod (p : Nat) (X : Mat2) (k : Nat) :
    mat2Pow p (mat2Mod p X) k = mat2Mod p (ipow X k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mat2Mul p (mat2Mod p X) (mat2Pow p (mat2Mod p X) k) = _
    rw [ih, mulmod]; rfl

theorem det_mod (p : Nat) (X : Mat2) :
    mat2Det p (mat2Mod p X) = (X.1 * X.2.2.2 - X.2.1 * X.2.2.1) % (p : ℤ) := by
  obtain ⟨a, b, c, d⟩ := X
  simp only [mat2Det, mat2Mod]
  have m := fun x : ℤ => Int.mod_modEq x (p : ℤ)
  exact ((m a).mul (m d)).sub ((m b).mul (m c))

theorem bad {P x y : ℤ} (hP : 3 ≤ P) (h : x % P = y % P) (h1 : 0 < |y - x|) (h2 : |y - x| ≤ 2) :
    False := by
  have hd : P ∣ y - x := Int.ModEq.dvd h
  have := Int.le_of_dvd h1 ((dvd_abs _ _).mpr hd)
  omega

theorem one_mod {p : Nat} (hp : 2 ≤ p) : (1 : ℤ) % (p : ℤ) = 1 :=
  Int.emod_eq_of_lt (by norm_num) (by omega)

theorem ipow_unip (n : Int) (k : Nat) : ipow (1, n, 0, 1) k = (1, (k : Int) * n, 0, 1) := by
  induction k with
  | zero => simp [ipow]
  | succ k ih =>
    simp only [ipow, ih, rawMul, Prod.mk.injEq]
    refine ⟨by ring, by push_cast; ring, by ring, by ring⟩

theorem unip_pow (p : Nat) (n : Int) (k : Nat) :
    mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n) := by
  unfold unipMat
  rw [pow_mod, ipow_unip]

theorem part1 (p : Nat) (n : Int) (hp : IsPrimeNat p) :
    mat2Det p (unipMat p n) = 1 ∧
      (∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n)) ∧
      ((p : Int) ∣ n → HasExactOrder p (unipMat p n) 1) ∧
      (¬ ((p : Int) ∣ n) → HasExactOrder p (unipMat p n) p) := by
  have hp2 := hp.1
  refine ⟨?_, unip_pow p n, ?_, ?_⟩
  · unfold unipMat; rw [det_mod]; simp [one_mod hp2]
  · intro hn
    refine ⟨one_pos, ?_, fun k hk hk1 => absurd hk1 (by omega)⟩
    rw [unip_pow]
    simp [unipMat, mat2Id, mat2Mod, Int.emod_eq_zero_of_dvd hn]
  · intro hn
    refine ⟨by omega, ?_, ?_⟩
    · rw [unip_pow]
      simp [unipMat, mat2Id, mat2Mod, Int.emod_eq_zero_of_dvd (dvd_mul_right (p : ℤ) n)]
    · intro k hk hkp h
      rw [unip_pow] at h
      simp only [unipMat, mat2Id, mat2Mod, Prod.mk.injEq] at h
      have h2 : (p : ℤ) ∣ (k : ℤ) * n := by
        have := h.2.1
        rw [Int.zero_emod] at this
        exact Int.dvd_of_emod_eq_zero this
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (prime_of hp)
      rcases hpr.dvd_or_dvd h2 with h3 | h3
      · have := Int.le_of_dvd (by omega) h3
        omega
      · exact hn h3

theorem fin_lemma : ∀ a b : Fin 12, (12 ∣ a.val * b.val ↔ 12 / Nat.gcd 12 b.val ∣ a.val) := by
  decide

theorem fin_lemma2 : ∀ b : Fin 12, (2 ∣ b.val ∨ 3 ∣ b.val) →
    (12 / Nat.gcd 12 b.val = 1 ∨ 12 / Nat.gcd 12 b.val = 2 ∨ 12 / Nat.gcd 12 b.val = 3 ∨
      12 / Nat.gcd 12 b.val = 4 ∨ 12 / Nat.gcd 12 b.val = 6) := by
  decide

theorem gcd_red (v : Nat) : Nat.gcd 12 v = Nat.gcd 12 (v % 12) := by
  rw [Nat.gcd_rec, Nat.gcd_comm]

theorem part2 (v e : Nat) : 12 ∣ e * v ↔ minGoodRedIndex v ∣ e := by
  unfold minGoodRedIndex
  have h1 : 12 ∣ e * v ↔ 12 ∣ (e % 12) * (v % 12) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  have hd : 12 / Nat.gcd 12 v ∣ 12 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 12 v)
  rw [h1, ← Nat.dvd_mod_iff hd, gcd_red v]
  have := fin_lemma ⟨e % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨v % 12, Nat.mod_lt _ (by norm_num)⟩
  simpa using this

theorem lift_dvd {l : Nat} (hl : l.Prime) (v k : Nat) (x : ℤ) (hk0 : 0 < k) (hk : ¬ k ∣ v)
    (h : (l : ℤ) ^ v ∣ x ^ k) : (l : ℤ) ^ (v + 1) ∣ x ^ k := by
  have hF : Fact l.Prime := ⟨hl⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow (by omega)]; exact dvd_zero _
  · rw [padicValInt_dvd_iff] at h ⊢
    have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx
    right
    rcases h with h | h
    · exact absurd h hxk
    · have e : padicValInt l (x ^ k) = k * padicValInt l x := by simp [padicValInt, Int.natAbs_pow]
      rw [e] at h ⊢
      rcases Nat.lt_or_ge v (k * padicValInt l x) with h' | h'
      · omega
      · have : v = k * padicValInt l x := by omega
        exact absurd ⟨_, this⟩ hk

theorem part3 (l v : Nat) (A B : Int) (hl : IsPrimeNat l) (h5 : 5 ≤ l)
    (hv : IsValAt l v (weierstrassD A B)) (hA : (l : Int) ^ v ∣ A * A * A) :
    (2 ∣ v ∨ 3 ∣ v) ∧
      (minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨
       minGoodRedIndex v = 3 ∨ minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6) := by
  have hlp := prime_of hl
  have h23 : 2 ∣ v ∨ 3 ∣ v := by
    by_contra hc
    push Not at hc
    obtain ⟨hD0, hDv, hDv1⟩ := hv
    have hA3 : (l : ℤ) ^ v ∣ A ^ 3 := by rw [pow_three, ← mul_assoc]; exact hA
    have hB : (l : ℤ) ^ v ∣ 27 * B ^ 2 := by
      have : 27 * B ^ 2 = weierstrassD A B - 4 * A ^ 3 := by unfold weierstrassD; ring
      rw [this]; exact dvd_sub hDv (dvd_mul_of_dvd_right hA3 _)
    have hcop : IsCoprime ((l : ℤ) ^ v) 27 := by
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime l 27 := by
        rw [Nat.Prime.coprime_iff_not_dvd hlp]
        intro hd
        have : l ∣ 3 := hlp.dvd_of_dvd_pow (show l ∣ 3 ^ 3 by norm_num; exact hd)
        have := Nat.le_of_dvd (by norm_num) this
        omega
      exact_mod_cast this
    have hB2 : (l : ℤ) ^ v ∣ B ^ 2 := hcop.dvd_of_dvd_mul_left hB
    have hA' := lift_dvd hlp v 3 A (by norm_num) hc.2 hA3
    have hB' := lift_dvd hlp v 2 B (by norm_num) hc.1 hB2
    apply hDv1
    have : weierstrassD A B = 4 * A ^ 3 + 27 * B ^ 2 := by unfold weierstrassD; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hA' _) (dvd_mul_of_dvd_right hB' _)
  refine ⟨h23, ?_⟩
  unfold minGoodRedIndex
  rw [gcd_red v]
  have := fin_lemma2 ⟨v % 12, Nat.mod_lt _ (by norm_num)⟩
  simp only at this
  apply this
  rcases h23 with h | h
  · left; exact (Nat.dvd_mod_iff (by norm_num)).mpr h
  · right; exact (Nat.dvd_mod_iff (by norm_num)).mpr h

end OMA.P_mo_268591

open OMA.S_mo_268591 OMA.P_mo_268591 in
/-- Unipotent powers reduce mod p via Int.ModEq; gcd formula by finite check mod 12; valuation lifting at l ≥ 5; tame matrices by explicit integer powers. -/
theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  refine ⟨part1, part2, part3, ?_, ?_⟩
  · intro p hp hp3
    have hp2 : 2 ≤ p := by omega
    have hP : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals first
      | (simp only [tameMat2, tameMat3, tameMat4, tameMat6, det_mod]; norm_num [one_mod hp2]; done)
      | (refine ⟨by norm_num, ?_, ?_⟩
         · simp only [tameMat2, tameMat3, tameMat4, tameMat6, pow_mod, mat2Id]
           norm_num [ipow, rawMul]
         · intro k hk hke h
           simp only [tameMat2, tameMat3, tameMat4, tameMat6, pow_mod, mat2Id] at h
           interval_cases k <;> simp only [ipow, rawMul, mat2Mod, Prod.mk.injEq] at h <;>
           first
             | (refine bad hP h.1 ?_ ?_ <;> norm_num <;> done)
             | (refine bad hP h.2.1 ?_ ?_ <;> norm_num <;> done)
             | (refine bad hP h.2.2.1 ?_ ?_ <;> norm_num <;> done)
             | (refine bad hP h.2.2.2 ?_ ?_ <;> norm_num <;> done)
             | (refine bad hP h ?_ ?_ <;> norm_num <;> done))
  · have p3 : IsPrimeNat 3 := Nat.prime_def.mp Nat.prime_three
    have p7 : IsPrimeNat 7 := Nat.prime_def.mp (by norm_num)
    refine ⟨?_, by decide, (part1 3 3 p3).2.2.1 (by norm_num), (part1 7 3 p7).2.2.2 (by norm_num),
      ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩ <;>
      (unfold IsValAt weierstrassD; norm_num)
