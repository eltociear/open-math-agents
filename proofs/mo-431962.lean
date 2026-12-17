import OMAStatements.S_mo_431962
import Mathlib

namespace OMA.P_mo_431962
open OMA.S_mo_431962

theorem σ_sub {R : Type} [CommRing R] (W : WittFrobData R) (a b : R) :
    W.σ (a - b) = W.σ a - W.σ b := by
  rw [sub_eq_add_neg, W.σ_add, W.σ_neg, ← sub_eq_add_neg]

theorem σInv_mul {R : Type} [CommRing R] (W : WittFrobData R) (a b : R) :
    W.σInv (a * b) = W.σInv a * W.σInv b := by
  have := W.σ_left (W.σInv a * W.σInv b)
  rw [W.σ_mul, W.σ_right, W.σ_right] at this
  exact this

theorem σInv_add {R : Type} [CommRing R] (W : WittFrobData R) (a b : R) :
    W.σInv (a + b) = W.σInv a + W.σInv b := by
  have := W.σ_left (W.σInv a + W.σInv b)
  rw [W.σ_add, W.σ_right, W.σ_right] at this
  exact this

theorem σInv_p {R : Type} [CommRing R] (W : WittFrobData R) : W.σInv W.p = W.p := by
  have := W.σ_left W.p
  rw [W.σ_p] at this
  exact this

theorem pow_even (p : Int) (m : Nat) (v : Int × Int) :
    intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) := by
  induction m with
  | zero => simp [intFrobPow]
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h]
    simp only [intFrobPow]
    rw [ih]
    simp only [Prod.mk.injEq]
    constructor <;> ring

theorem pow_odd (p : Int) (m : Nat) (v : Int × Int) :
    intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1) := by
  simp only [intFrobPow]
  rw [OMA.P_mo_431962.pow_even]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

theorem not_dvd_pow (p : Int) (n : Nat) (hp : 2 ≤ p) : ¬ p ^ (n + 1) ∣ p ^ n := by
  intro h
  have hpos : 0 < p ^ n := pow_pos (by omega) n
  have := Int.le_of_dvd hpos h
  rw [pow_succ] at this
  nlinarith

end OMA.P_mo_431962

/-- Direct algebra from the sigma axioms plus induction on the Frobenius iterate. -/
theorem OMA.solution : type_of% @OMA.S_mo_431962.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ W v a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_431962.frob11, OMA.S_mo_431962.versch11]
      rw [W.σ_mul, W.σ_right, W.σ_right, W.σ_p]
    · simp only [OMA.S_mo_431962.frob11, OMA.S_mo_431962.versch11]
      rw [OMA.P_mo_431962.σInv_mul, W.σ_left, W.σ_left, OMA.P_mo_431962.σInv_p]
    · simp only [OMA.S_mo_431962.frob11, OMA.S_mo_431962.versch11,
        OMA.S_mo_431962.sympPairing]
      simp only [OMA.P_mo_431962.σ_sub, W.σ_mul, W.σ_right, W.σ_p]
      ring
    · simp only [OMA.S_mo_431962.frob11, OMA.S_mo_431962.sympPairing]
      rw [OMA.P_mo_431962.σ_sub, W.σ_mul, W.σ_mul]
      ring
  · intro R _ W a c ha hc v
    have hci : W.σInv c = W.σ c := by
      conv_lhs => rw [← hc]
      exact W.σ_left _
    have hai : W.σInv a = W.σ a := by
      conv_lhs => rw [← ha]
      exact W.σ_left _
    constructor
    · simp only [OMA.S_mo_431962.frob11, OMA.S_mo_431962.quatEnd, Prod.mk.injEq]
      simp only [W.σ_add, W.σ_mul, hc, ha, W.σ_p]
      constructor <;> ring
    · simp only [OMA.S_mo_431962.versch11, OMA.S_mo_431962.quatEnd, Prod.mk.injEq]
      simp only [OMA.P_mo_431962.σInv_add, OMA.P_mo_431962.σInv_mul, hci, hai, OMA.P_mo_431962.σInv_p, W.σ_left]
      constructor <;> ring
  · intro M F V pmul e1 hFV hVF he
    refine ⟨rfl, ?_, he.symm, ?_⟩
    · rw [he, hFV]
    · rw [hVF]
  ·
    intro p m v
    exact ⟨OMA.P_mo_431962.pow_even p m v, OMA.P_mo_431962.pow_odd p m v⟩
  · intro p n hp hn
    constructor
    · intro v
      rw [OMA.P_mo_431962.pow_even]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h, OMA.P_mo_431962.pow_odd]
      rintro ⟨-, h2⟩
      simp at h2
      exact OMA.P_mo_431962.not_dvd_pow p k hp h2
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      simp only [OMA.S_mo_431962.zeroModPair, OMA.S_mo_431962.intFrobPow]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨dvd_mul_right _ _, h⟩
    · intro v
      have h := OMA.P_mo_431962.pow_even p 2 v
      simp only [show 2 * 2 = 4 from rfl] at h
      rw [h]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    · have h := OMA.P_mo_431962.pow_odd p 1 (1, 0)
      simp only [show 2 * 1 + 1 = 3 from rfl] at h
      rw [h]
      rintro ⟨-, h2⟩
      simp at h2
      exact OMA.P_mo_431962.not_dvd_pow p 1 hp (by simpa using h2)
    · rintro ⟨h1, -⟩
      exact OMA.P_mo_431962.not_dvd_pow p 1 hp (by simpa using h1)
