import OMAStatements.S_mo_304437
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic

namespace OMA.P_mo_304437
open OMA.S_mo_304437 PowerSeries

theorem sr_eq (m : Nat) (f : Nat → Int) : sumRange m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sb_eq (m : Nat) (f : Nat → Int) : sumBelow m (fun j _ => f j) = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

noncomputable def P {n : Nat} (u : ChowPn n) : PowerSeries Int := PowerSeries.mk (coeffOrZero u)

theorem coeff_P {n : Nat} (u : ChowPn n) (i : Nat) : coeff i (P u) = coeffOrZero u i := by
  simp [P]

theorem mul_eq {n : Nat} (u v : ChowPn n) (k : Fin (n + 1)) :
    chowMul u v k = coeff k.val (P u * P v) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, chowMul, sr_eq]
  simp [P]

theorem agree_mul (A A' B B' : PowerSeries Int) (n : Nat)
    (hA : ∀ i ≤ n, coeff i A = coeff i A') (hB : ∀ i ≤ n, coeff i B = coeff i B') :
    ∀ k ≤ n, coeff k (A * B) = coeff k (A' * B') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have := Finset.mem_antidiagonal.1 hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

theorem agree_P_mul {n : Nat} (u v : ChowPn n) :
    ∀ i ≤ n, coeff i (P (chowMul u v)) = coeff i (P u * P v) := by
  intro i hi
  rw [coeff_P, coeffOrZero, dif_pos hi, mul_eq]

theorem m_assoc {n : Nat} (f g h : ChowPn n) :
    chowMul (chowMul f g) h = chowMul f (chowMul g h) := by
  funext k
  rw [mul_eq, mul_eq, agree_mul _ (P f * P g) _ (P h) n (agree_P_mul f g) (fun _ _ => rfl) k (by omega),
    agree_mul (P f) (P f) _ (P g * P h) n (fun _ _ => rfl) (agree_P_mul g h) k (by omega), mul_assoc]

theorem m_comm {n : Nat} (f g : ChowPn n) : chowMul f g = chowMul g f := by
  funext k; rw [mul_eq, mul_eq, mul_comm]

theorem P_one (n : Nat) : P (chowOne n) = 1 := by
  ext i
  rw [coeff_P, coeffOrZero, coeff_one]
  split_ifs <;> simp_all [chowOne]

theorem m_one {n : Nat} (f : ChowPn n) : chowMul f (chowOne n) = f := by
  funext k
  rw [mul_eq, P_one, mul_one, coeff_P, coeffOrZero, dif_pos (by omega)]

theorem one_m {n : Nat} (f : ChowPn n) : chowMul (chowOne n) f = f := by
  rw [m_comm, m_one]

theorem unit_mul {n : Nat} (f g : ChowPn n) (hf : IsUnitChern f) (hg : IsUnitChern g) :
    IsUnitChern (chowMul f g) := by
  unfold IsUnitChern at *
  simp only [chowMul, sumRange, coeffOrZero]
  simp
  rw [show ((0 : Fin (n+1))) = ⟨0, Nat.zero_lt_succ n⟩ from rfl, hf, hg, one_mul]

theorem inv_succ (n : Nat) (c : ChowPn n) (k : Nat) :
    chowInvCoeff n c (k + 1) =
      -(∑ j ∈ Finset.range (k + 1), coeffOrZero c (k + 1 - j) * chowInvCoeff n c j) := by
  rw [chowInvCoeff]
  exact congrArg _ (sb_eq (k + 1) (fun j => coeffOrZero c (k + 1 - j) * chowInvCoeff n c j))

theorem inv_zero (n : Nat) (c : ChowPn n) : chowInvCoeff n c 0 = 1 := by
  rw [chowInvCoeff]

theorem cz_inv (n : Nat) (c : ChowPn n) (j : Nat) (hj : j ≤ n) :
    coeffOrZero (chowInv n c) j = chowInvCoeff n c j := by
  rw [coeffOrZero, dif_pos hj]; rfl

theorem mul_inv {n : Nat} (c : ChowPn n) (hc : IsUnitChern c) :
    chowMul c (chowInv n c) = chowOne n := by
  have hc0 : coeffOrZero c 0 = 1 := by rw [coeffOrZero, dif_pos (by omega)]; exact hc
  funext k
  obtain ⟨k, hk⟩ := k
  simp only [chowMul, sr_eq, chowOne]
  rw [Finset.sum_congr rfl (g := fun i => coeffOrZero c i * chowInvCoeff n c (k - i))
    (fun i hi => by rw [cz_inv n c _ (by omega)])]
  cases k with
  | zero => simp [hc0, inv_zero]
  | succ m =>
    have hrefl : ∑ k ∈ Finset.range (m + 1), coeffOrZero c (k + 1) * chowInvCoeff n c (m + 1 - (k + 1))
        = ∑ j ∈ Finset.range (m + 1), coeffOrZero c (m + 1 - j) * chowInvCoeff n c j := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      simp at hj
      rw [show m + 1 - 1 - j + 1 = m + 1 - j by omega, show m + 1 - (m + 1 - j) = j by omega]
    rw [Finset.sum_range_succ', Nat.sub_zero, hrefl, hc0, one_mul, inv_succ]
    simp

theorem inv_unique {n : Nat} (c d : ChowPn n) (hc : IsUnitChern c)
    (h : chowMul c d = chowOne n) : d = chowInv n c := by
  calc d = chowMul (chowMul c d) (chowInv n c) := by
          rw [m_comm c d, m_assoc, mul_inv c hc, m_one]
    _ = chowInv n c := by rw [h, one_m]

theorem cancel {n : Nat} (a x y : ChowPn n) (ha : IsUnitChern a)
    (h : chowMul a x = chowMul a y) : x = y := by
  have : chowMul (chowInv n a) (chowMul a x) = chowMul (chowInv n a) (chowMul a y) := by rw [h]
  rwa [← m_assoc, ← m_assoc, m_comm (chowInv n a), mul_inv a ha, one_m, one_m] at this

theorem inv_one (n : Nat) : chowInv n (chowOne n) = chowOne n :=
  (inv_unique _ _ (by simp [IsUnitChern, chowOne]) (m_one _)).symm

theorem res_eq {n : Nat} {Shv : Type} (Exact : Shv → Shv → Shv → Prop) (LocFree : Shv → Prop)
    (c : Shv → ChowPn n) (hu : ∀ F, IsUnitChern (c F))
    (hw : ∀ A B C, Exact A B C → c B = chowMul (c A) (c C)) :
    ∀ F res, HasRes Exact LocFree F res → c F = altChern c res := by
  intro F res h
  induction h with
  | single hE => simp only [altChern]; rw [inv_one, m_one]
  | @step F K E rest hE hex hrest ih =>
    simp only [altChern]
    rw [hw _ _ _ hex, ← ih, m_comm (c K), m_assoc, mul_inv _ (hu K), m_one]

theorem res_uniq {n : Nat} {Shv : Type} (Exact : Shv → Shv → Shv → Prop) (LocFree : Shv → Prop)
    (c1 c2 : Shv → ChowPn n) (hu1 : ∀ F, IsUnitChern (c1 F))
    (hw1 : ∀ A B C, Exact A B C → c1 B = chowMul (c1 A) (c1 C))
    (hw2 : ∀ A B C, Exact A B C → c2 B = chowMul (c2 A) (c2 C))
    (hl : ∀ E, LocFree E → c1 E = c2 E) :
    ∀ F res, HasRes Exact LocFree F res → c1 F = c2 F := by
  intro F res h
  induction h with
  | single hE => exact hl _ hE
  | @step F K E rest hE hex hrest ih =>
    apply cancel (c1 K) _ _ (hu1 K)
    rw [← hw1 _ _ _ hex, hl _ hE, hw2 _ _ _ hex, ih]

theorem inv2 (n : Nat) : ∀ j ≤ n, chowInvCoeff n (chowLine n (-2)) j = 2 ^ j := by
  intro j
  induction j with
  | zero => intro _; rw [inv_zero]; rfl
  | succ j ih =>
    intro hj
    rw [inv_succ, Finset.sum_eq_single j]
    · rw [ih (by omega), show j + 1 - j = 1 by omega, coeffOrZero, dif_pos (by omega)]
      simp [chowLine]; ring
    · intro i hi hij
      simp at hi
      rw [coeffOrZero, dif_pos (by omega)]
      simp only [chowLine]
      rw [if_neg (by omega), if_neg (by omega), zero_mul]
    · intro h; simp at h

end OMA.P_mo_304437

open OMA.S_mo_304437 OMA.P_mo_304437 PowerSeries in
/-- Model A*(P^n) by power-series coefficients up to degree n: ring laws, explicit inverse
recursion, Whitney induction along resolutions/line sums, and (1-h)^2/(1-2h) coefficients. -/
theorem OMA.solution : type_of% @OMA.S_mo_304437.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨m_comm, m_assoc, m_one, unit_mul, ?_⟩
    intro c hc
    refine ⟨?_, mul_inv c hc, fun d hd => inv_unique c d hc hd⟩
    show chowInvCoeff n c 0 = 1
    exact inv_zero n c
  · intro n Shv Exact LocFree
    refine ⟨res_eq Exact LocFree, ?_, ?_⟩
    · intro c1 c2 hu1 _ hw1 hw2 hl
      exact res_uniq Exact LocFree c1 c2 hu1 hw1 hw2 hl
    · intro c hu hw F res1 res2 h1 h2
      rw [← res_eq Exact LocFree c hu hw F res1 h1, ← res_eq Exact LocFree c hu hw F res2 h2]
  · intro n Shv Exact line c hu hw hl
    have hls : ∀ E ds, IsLineSum Exact line E ds → c E = prodLine n ds := by
      intro E ds h
      induction h with
      | single d => simp only [prodLine]; rw [m_one, hl]
      | cons hex hA ih => simp only [prodLine]; rw [hw _ _ _ hex, hl, ih]
    refine ⟨hls, ?_⟩
    intro c' hu' hw' hl'
    have hls' : ∀ E ds, IsLineSum Exact line E ds → c' E = prodLine n ds := by
      intro E ds h
      induction h with
      | single d => simp only [prodLine]; rw [m_one, hl']
      | cons hex hA ih => simp only [prodLine]; rw [hw' _ _ _ hex, hl', ih]
    exact res_uniq Exact _ c c' hu hw hw' (fun E ⟨ds, h⟩ => by rw [hls E ds h, hls' E ds h])
  · intro n
    dsimp only
    intro k
    set Q : PowerSeries Int := PowerSeries.mk (fun j => (2 : Int) ^ j) with hQ
    have hA : ∀ i ≤ n, coeff i (P (chowLine n (-1))) = coeff i ((1 : PowerSeries Int) - X) := by
      intro i hi
      rw [coeff_P, coeffOrZero, dif_pos hi, map_sub, coeff_one, coeff_X]
      simp only [chowLine]
      split_ifs <;> simp_all
    have hB : ∀ i ≤ n, coeff i (P (chowInv n (chowLine n (-2)))) = coeff i Q := by
      intro i hi
      rw [coeff_P, cz_inv _ _ _ hi, inv2 n i hi, hQ, coeff_mk]
    have hAA := agree_mul _ _ _ _ n hA hA
    have hAA' : ∀ i ≤ n, coeff i (P (chowMul (chowLine n (-1)) (chowLine n (-1)))) =
        coeff i (((1 : PowerSeries Int) - X) * (1 - X)) := fun i hi => by
      rw [agree_P_mul _ _ i hi, hAA i hi]
    have key : chowMul (chowMul (chowLine n (-1)) (chowLine n (-1))) (chowInv n (chowLine n (-2))) k
        = coeff k.val (((1 : PowerSeries Int) - X) * (1 - X) * Q) := by
      rw [mul_eq]; exact agree_mul _ _ _ _ n hAA' hB k.val (by omega)
    have e : ((1 : PowerSeries Int) - X) * (1 - X) * Q = Q - 2 * (X * Q) + X * (X * Q) := by ring
    rw [key, e]
    have hc2 : ∀ m, coeff (m + 1) ((2 : PowerSeries Int) * (X * Q)) = 2 * coeff m Q := by
      intro m
      rw [show (2 : PowerSeries Int) = C (2 : Int) by simp, coeff_C_mul, coeff_succ_X_mul]
    obtain ⟨k, hk⟩ := k
    refine ⟨?_, ?_, ?_⟩
    · intro h0; simp only at h0; subst h0
      simp [hQ, coeff_zero_X_mul]
    · intro h1; simp only at h1; subst h1
      rw [map_add, map_sub, hc2 0, coeff_succ_X_mul, coeff_zero_X_mul]
      simp [hQ]
    · intro h2
      simp only at h2
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have h2c : coeff (m + 2) ((2 : PowerSeries Int) * (X * Q)) = 2 * coeff (m + 1) Q := by
        rw [show (2 : PowerSeries Int) = C (2 : Int) by simp, coeff_C_mul, coeff_succ_X_mul]
      rw [map_add, map_sub, h2c, coeff_succ_X_mul, coeff_succ_X_mul]
      simp [hQ]
      ring
