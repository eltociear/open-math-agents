import OMAStatements.S_mo_484466
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic

namespace OMA.P_mo_484466
open OMA.S_mo_484466 PowerSeries

theorem fs_eq (m : Nat) (f : Nat → Int) : finSum m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

def ext {n : Nat} (u : CohVec n) (i : Nat) : Int := if h : i < n + 1 then u ⟨i, h⟩ else 0

noncomputable def P {n : Nat} (u : CohVec n) : PowerSeries Int := PowerSeries.mk (ext u)

theorem coeff_P {n : Nat} (u : CohVec n) (i : Nat) : coeff i (P u) = ext u i := by
  simp [P]

theorem trunc_eq {n : Nat} (u v : CohVec n) (k : Fin (n + 1)) :
    truncMul u v k = coeff k.val (P u * P v) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, truncMul, fs_eq]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k.val := by simp at hj; omega
  rw [dif_pos hj', coeff_P, coeff_P, ext, ext, dif_pos (by omega), dif_pos (by omega)]

theorem coeff_mul_congr (A A' B : PowerSeries Int) (k : Nat)
    (h : ∀ i ≤ k, coeff i A = coeff i A') : coeff k (A * B) = coeff k (A' * B) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p.1 (by have := Finset.mem_antidiagonal.1 hp; omega)]

theorem coeff_P_trunc {n : Nat} (u v : CohVec n) (i : Nat) (hi : i < n + 1) :
    coeff i (P (truncMul u v)) = coeff i (P u * P v) := by
  rw [coeff_P, ext, dif_pos hi, trunc_eq]

theorem trunc_assoc {n : Nat} (u v w : CohVec n) :
    truncMul (truncMul u v) w = truncMul u (truncMul v w) := by
  funext k
  rw [trunc_eq, trunc_eq, coeff_mul_congr _ (P u * P v) _ _
    (fun i hi => coeff_P_trunc u v i (by omega)), mul_comm (P u) (P (truncMul v w)),
    coeff_mul_congr _ (P v * P w) _ _ (fun i hi => coeff_P_trunc v w i (by omega))]
  ring_nf

theorem trunc_comm {n : Nat} (u v : CohVec n) : truncMul u v = truncMul v u := by
  funext k; rw [trunc_eq, trunc_eq, mul_comm]

theorem P_one (n : Nat) : P (vecOne n) = 1 := by
  ext i
  rw [coeff_P, ext, coeff_one]
  split_ifs with h1 h2 h2 <;> simp_all [vecOne]

theorem trunc_one {n : Nat} (u : CohVec n) : truncMul (vecOne n) u = u := by
  funext k
  rw [trunc_eq, P_one, one_mul, coeff_P, ext, dif_pos k.isLt]

theorem P_add {n : Nat} (u v : CohVec n) : P (vecAdd u v) = P u + P v := by
  ext i
  rw [map_add, coeff_P, coeff_P, coeff_P, ext, ext, ext]
  split_ifs <;> simp [vecAdd]

theorem trunc_add {n : Nat} (u v w : CohVec n) :
    truncMul u (vecAdd v w) = vecAdd (truncMul u v) (truncMul u w) := by
  funext k
  show _ = truncMul u v k + truncMul u w k
  rw [trunc_eq, trunc_eq, trunc_eq, P_add, mul_add, map_add]

theorem embed_mul {n : Nat} (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (kawasakiMul L u v) = truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  simp only [kawasakiEmbed, kawasakiMul, truncMul, fs_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k.val := by simp at hj; omega
  rw [dif_pos hj', dif_pos hj']
  have hd : L.scale k.val ∣ L.scale j * L.scale (k.val - j) := by
    have := L.scale_dvd j (k.val - j) (by omega)
    rwa [show j + (k.val - j) = k.val by omega] at this
  have hc : ((L.scale k.val : Int) * ((L.scale j * L.scale (k.val - j) / L.scale k.val : Nat) : Int))
      = (L.scale j : Int) * L.scale (k.val - j) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]; push_cast; ring
  simp only [Int.ofNat_eq_natCast]
  calc (L.scale k.val : Int) * (((L.scale j * L.scale (k.val - j) / L.scale k.val : Nat) : Int) *
        u ⟨j, _⟩ * v ⟨k.val - j, _⟩)
      = ((L.scale k.val : Int) * ((L.scale j * L.scale (k.val - j) / L.scale k.val : Nat) : Int))
          * u ⟨j, by omega⟩ * v ⟨k.val - j, by omega⟩ := by ring
    _ = _ := by rw [hc]; ring

theorem embed_inj {n : Nat} (L : KawasakiScale n) (u v : CohVec n)
    (h : kawasakiEmbed L u = kawasakiEmbed L v) : u = v := by
  funext k
  have := congrFun h k
  simp only [kawasakiEmbed, Int.ofNat_eq_natCast] at this
  have hp : (L.scale k.val : Int) ≠ 0 := by
    have := L.scale_pos k.val (by omega); omega
  exact mul_left_cancel₀ hp this

theorem embed_one {n : Nat} (L : KawasakiScale n) : kawasakiEmbed L (vecOne n) = vecOne n := by
  funext k
  simp only [kawasakiEmbed, vecOne]
  split_ifs with h
  · rw [h, L.scale_zero]; rfl
  · simp

theorem embed_add {n : Nat} (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (vecAdd u v) = vecAdd (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k; simp only [kawasakiEmbed, vecAdd]; ring

def mkL (c : Nat) (hc : 0 < c) : KawasakiScale 2 where
  scale k := if k = 0 then 1 else c
  scale_zero := rfl
  scale_pos k _ := by split_ifs <;> omega
  scale_dvd j k h := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact Dvd.intro c rfl

theorem mkL_val (c : Nat) (hc : 0 < c) (u v : CohVec 2) :
    kawasakiMul (mkL c hc) u v ⟨2, by omega⟩ =
      u ⟨0, by omega⟩ * v ⟨2, by omega⟩ + (c : Int) * u ⟨1, by omega⟩ * v ⟨1, by omega⟩ +
        u ⟨2, by omega⟩ * v ⟨0, by omega⟩ := by
  simp only [kawasakiMul, finSum, mkL]
  have h1 : c * c / c = c := Nat.mul_div_cancel _ hc
  have h2 : 1 * c / c = 1 := by rw [one_mul, Nat.div_self hc]
  have h3 : c * 1 / c = 1 := by rw [mul_one, Nat.div_self hc]
  have h4 : (c : Int) / c = 1 := Int.ediv_self (by omega)
  simp [h1, h4]

end OMA.P_mo_484466

open OMA.S_mo_484466 OMA.P_mo_484466 in
/-- Scale map into Z[t]/(t^{n+1}) (modelled by power series coefficients) is an injective
multiplicative embedding, transporting ring laws; companion shift iterates computed by induction;
explicit scales for the examples. -/
theorem OMA.solution : type_of% @OMA.S_mo_484466.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n L u v w
    refine ⟨embed_mul L u v, embed_inj L u v, ?_, ?_, ?_, ?_⟩
    · apply embed_inj L
      rw [embed_mul, embed_mul, embed_mul, embed_mul, trunc_assoc]
    · apply embed_inj L
      rw [embed_mul, embed_mul, trunc_comm]
    · apply embed_inj L
      rw [embed_mul, embed_one, trunc_one]
    · apply embed_inj L
      rw [embed_mul, embed_add, embed_add, embed_mul, embed_mul, trunc_add]
  · intro n c
    have key : ∀ k, k ≤ n → ∀ hk : k < n + 1, iterShift c k (vecOne n) = vecBasis n ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _ _
        funext i
        simp only [iterShift, vecOne, vecBasis, Fin.ext_iff]
      | succ k ih =>
        intro hk _
        rw [iterShift, ih (by omega) (by omega)]
        funext i
        obtain ⟨i, hi⟩ := i
        have hnk : n ≠ k := by omega
        simp only [chernShift, vecBasis, Fin.ext_iff]
        cases i with
        | zero => simp [hnk]
        | succ i => simp [hnk]
    refine ⟨fun k => key k.val (by omega) k.isLt, ?_⟩
    intro i
    rw [iterShift, key n le_rfl (by omega)]
    obtain ⟨i, hi⟩ := i
    simp only [chernShift, vecBasis, Fin.ext_iff]
    cases i with
    | zero => simp
    | succ i =>
      have : i ≠ n := by omega
      simp [this]
  · intro a b ha hb
    refine ⟨mkL (a * b) (Nat.mul_pos ha hb), rfl, rfl, ?_⟩
    rw [mkL_val]
    simp [vecBasis]
  · refine ⟨mkL 6 (by norm_num), ?_, ?_, ?_⟩
    · rw [mkL_val]; simp [vecBasis]
    · intro u v hu hv
      refine ⟨u ⟨1, by omega⟩ * v ⟨1, by omega⟩, ?_⟩
      rw [mkL_val, hu, hv]; push_cast; ring
    · decide
