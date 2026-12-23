import OMAStatements.S_mo_177921
import Mathlib

namespace OMA.P_mo_177921
open OMA.S_mo_177921

theorem sgn_sq (k : ℕ) : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

theorem sgn_sub (a b : ℕ) (h : b ≤ a) :
    (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ a * (-1 : ℚ) ^ b := by
  have e : (-1 : ℚ) ^ (a - b) * (-1 : ℚ) ^ b = (-1 : ℚ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  calc (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ (a - b) * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by
        rw [sgn_sq, mul_one]
    _ = (-1 : ℚ) ^ a * (-1 : ℚ) ^ b := by rw [← mul_assoc, e]

/-- The ramp `max (x + k - n + 1) 0`. -/
def ramp (n k x : ℕ) : ℚ := if n ≤ x + k then ((x : ℚ) + k - n + 1) else 0

theorem ramp_pos (n k x : ℕ) (h : n ≤ x + k) : ramp n k x = (x : ℚ) + k - n + 1 := if_pos h

theorem ramp_neg (n k x : ℕ) (h : x + k < n) : ramp n k x = 0 := if_neg (by omega)

/-- Unsigned closed form of the Plücker matrix entries. -/
def fN (n k x : ℕ) : ℚ := ramp n k x - ((x : ℚ) + 1) * ((k : ℚ) + 1) / ((n : ℚ) + 1)

theorem Mform (n : ℕ) (j k : Fin n) :
    pluckerMatrix n j k =
      (-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ n * ((-1 : ℚ) ^ j.1 * fN n k.1 j.1) := by
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  unfold pluckerMatrix cotangentEntry zeroSectionWeight fN
  rw [pow_succ]
  by_cases h : n ≤ j.1 + k.1
  · rw [if_pos h, ramp_pos n k.1 j.1 h, sgn_sub _ _ h, pow_add]
    push_cast [Nat.cast_sub h]
    rcases neg_one_pow_eq_or ℚ n with e | e <;> rw [e] <;> field_simp <;> ring
  · rw [if_neg h, ramp_neg n k.1 j.1 (by omega)]
    push_cast
    rcases neg_one_pow_eq_or ℚ n with e | e <;> rw [e] <;> field_simp <;> ring

theorem Msym (n : ℕ) (i j : Fin n) :
    pluckerMatrix n (Fin.rev i) (Fin.rev j) = pluckerMatrix n i j := by
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hi2 := i.2
  have hj2 := j.2
  have ri : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  have rj : (Fin.rev j).1 = n - (j.1 + 1) := Fin.val_rev j
  have hi : (((Fin.rev i).1 : ℕ) : ℚ) = (n : ℚ) - 1 - i.1 := by
    rw [ri, Nat.cast_sub (by omega)]; push_cast; ring
  have hj : (((Fin.rev j).1 : ℕ) : ℚ) = (n : ℚ) - 1 - j.1 := by
    rw [rj, Nat.cast_sub (by omega)]; push_cast; ring
  have si : (-1 : ℚ) ^ (Fin.rev i).1 = -((-1 : ℚ) ^ n * (-1 : ℚ) ^ i.1) := by
    rw [ri, sgn_sub _ _ (by omega), pow_succ]; ring
  have sj : (-1 : ℚ) ^ (Fin.rev j).1 = -((-1 : ℚ) ^ n * (-1 : ℚ) ^ j.1) := by
    rw [rj, sgn_sub _ _ (by omega), pow_succ]; ring
  rw [Mform, Mform, si, sj]
  unfold fN
  rw [hi, hj]
  rcases lt_trichotomy (i.1 + j.1 + 1) n with h | h | h
  · rw [ramp_pos n (Fin.rev j).1 (Fin.rev i).1 (by omega), ramp_neg n j.1 i.1 (by omega), hi, hj]
    rcases neg_one_pow_eq_or ℚ n with e | e <;> rw [e] <;> field_simp <;> ring
  · rw [ramp_neg n (Fin.rev j).1 (Fin.rev i).1 (by omega), ramp_neg n j.1 i.1 (by omega)]
    have hc : ((j.1 : ℕ) : ℚ) = (n : ℚ) - 1 - i.1 := by
      have : ((i.1 + j.1 + 1 : ℕ) : ℚ) = (n : ℚ) := by rw [h]
      push_cast at this
      linarith
    rw [hc]
    rcases neg_one_pow_eq_or ℚ n with e | e <;> rw [e] <;> field_simp <;> ring
  · rw [ramp_neg n (Fin.rev j).1 (Fin.rev i).1 (by omega), ramp_pos n j.1 i.1 (by omega)]
    rcases neg_one_pow_eq_or ℚ n with e | e <;> rw [e] <;> field_simp <;> ring

theorem PP (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = ∑ i : Fin n, ∑ j : Fin n, c i * pluckerMatrix n i j * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing pluckerMatrix
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem dual_eq (n : ℕ) (c : Fin n → ℚ) (i : Fin n) : gkzDual n c i = c (Fin.rev i) := by
  unfold gkzDual
  congr 1
  apply Fin.ext
  rw [Fin.val_rev]
  show n - 1 - i.1 = n - (i.1 + 1)
  omega

theorem rev_sum (n : ℕ) (g : Fin n → Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, g (Fin.rev i) (Fin.rev j)) = ∑ i : Fin n, ∑ j : Fin n, g i j :=
  (Finset.sum_congr rfl
    (fun i _ => Equiv.sum_comp Fin.revPerm (fun j => g (Fin.rev i) j))).trans
    (Equiv.sum_comp Fin.revPerm (fun i => ∑ j : Fin n, g i j))

theorem part2 (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = pluckerPairing n (gkzDual n c) (gkzDual n d) := by
  rw [PP, PP]
  symm
  calc (∑ i : Fin n, ∑ j : Fin n, gkzDual n c i * pluckerMatrix n i j * gkzDual n d j)
      = ∑ i : Fin n, ∑ j : Fin n,
          (fun a b => c a * pluckerMatrix n (Fin.rev a) (Fin.rev b) * d b)
            (Fin.rev i) (Fin.rev j) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        show _ = c (Fin.rev i) * pluckerMatrix n (Fin.rev (Fin.rev i)) (Fin.rev (Fin.rev j)) *
          d (Fin.rev j)
        rw [Fin.rev_rev, Fin.rev_rev, dual_eq, dual_eq]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (fun a b => c a * pluckerMatrix n (Fin.rev a) (Fin.rev b) * d b) i j :=
        rev_sum n (fun a b => c a * pluckerMatrix n (Fin.rev a) (Fin.rev b) * d b)
    _ = ∑ i : Fin n, ∑ j : Fin n, c i * pluckerMatrix n i j * d j := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        show c i * pluckerMatrix n (Fin.rev i) (Fin.rev j) * d j = _
        rw [Msym]

/-- The inverse matrix on natural-number indices. -/
def InvN (n i x : ℕ) : ℚ :=
  if i + x + 1 = n then 2 else if i + x + 2 = n ∨ i + x = n then 1 else 0

theorem Ssum (n i : ℕ) (hi : i < n) (G : ℕ → ℚ) :
    (∑ x ∈ Finset.range (n + 1), InvN n i x * G x) =
      2 * G (n - 1 - i) + (if i + 1 = n then 0 else G (n - 2 - i)) + G (n - i) := by
  have hx : ∀ x, InvN n i x * G x = (if x = n - 1 - i then 2 * G x else 0) +
      (if x + 2 + i = n then G x else 0) + (if x = n - i then G x else 0) := by
    intro x
    unfold InvN
    split_ifs <;> first | (exfalso; omega) | ring
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (n + 1)) (n - 1 - i) (fun x => 2 * G x),
    if_pos (Finset.mem_range.mpr (by omega)),
    Finset.sum_ite_eq' (Finset.range (n + 1)) (n - i) (fun x => G x),
    if_pos (Finset.mem_range.mpr (by omega))]
  congr 2
  by_cases h : i + 1 = n
  · rw [if_pos h]
    exact Finset.sum_eq_zero (fun x _ => if_neg (by omega))
  · rw [if_neg h, Finset.sum_eq_single (n - 2 - i)]
    · exact if_pos (by omega)
    · intro x _ hx'
      exact if_neg (by omega)
    · intro hh
      exact absurd (Finset.mem_range.mpr (by omega)) hh

theorem fN_n (n k : ℕ) : fN n k n = 0 := by
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  unfold fN
  rw [ramp_pos n k n (by omega)]
  field_simp
  ring

theorem fN_0 (n k : ℕ) (hk : k < n) :
    2 * fN n k 0 - fN n k 1 = -(if k + 1 = n then (1 : ℚ) else 0) := by
  unfold fN
  by_cases h : k + 1 = n
  · rw [if_pos h, ramp_neg n k 0 (by omega), ramp_pos n k 1 (by omega)]
    have hc : (k : ℚ) = (n : ℚ) - 1 := by
      have : ((k + 1 : ℕ) : ℚ) = (n : ℚ) := by rw [h]
      push_cast at this
      linarith
    push_cast
    rw [hc]
    ring
  · rw [if_neg h, ramp_neg n k 0 (by omega), ramp_neg n k 1 (by omega)]
    push_cast
    ring

theorem fN_a (n k y : ℕ) :
    2 * fN n k (y + 1) - fN n k y - fN n k (y + 2) =
      -(if y + k + 2 = n then (1 : ℚ) else 0) := by
  unfold fN
  rcases (by omega : n ≤ y + k ∨ n = y + k + 1 ∨ n = y + k + 2 ∨ y + k + 2 < n) with
    h | h | h | h
  · rw [if_neg (by omega), ramp_pos n k (y + 1) (by omega), ramp_pos n k y (by omega),
      ramp_pos n k (y + 2) (by omega)]
    push_cast
    ring
  · rw [if_neg (by omega), ramp_pos n k (y + 1) (by omega), ramp_neg n k y (by omega),
      ramp_pos n k (y + 2) (by omega)]
    have hc : (k : ℚ) = (n : ℚ) - y - 1 := by
      have : ((y + k + 1 : ℕ) : ℚ) = (n : ℚ) := by rw [← h]
      push_cast at this
      linarith
    push_cast
    rw [hc]
    ring
  · rw [if_pos (by omega), ramp_neg n k (y + 1) (by omega), ramp_neg n k y (by omega),
      ramp_pos n k (y + 2) (by omega)]
    have hc : (k : ℚ) = (n : ℚ) - y - 2 := by
      have : ((y + k + 2 : ℕ) : ℚ) = (n : ℚ) := by rw [← h]
      push_cast at this
      linarith
    push_cast
    rw [hc]
    ring
  · rw [if_neg (by omega), ramp_neg n k (y + 1) (by omega), ramp_neg n k y (by omega),
      ramp_neg n k (y + 2) (by omega)]
    push_cast
    ring

theorem inv_left (n : ℕ) : pluckerInvMatrix n * pluckerMatrix n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi2 := i.2
  have hk2 := k.2
  have h1 : ∀ j : Fin n, pluckerInvMatrix n i j * pluckerMatrix n j k =
      (-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ n * (InvN n i.1 j.1 * ((-1 : ℚ) ^ j.1 * fN n k.1 j.1)) := by
    intro j
    rw [Mform]
    show InvN n i.1 j.1 * _ = _
    ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun x => InvN n i.1 x * ((-1 : ℚ) ^ x * fN n k.1 x)) n]
  have h2 : (∑ x ∈ Finset.range n, InvN n i.1 x * ((-1 : ℚ) ^ x * fN n k.1 x)) =
      ∑ x ∈ Finset.range (n + 1), InvN n i.1 x * ((-1 : ℚ) ^ x * fN n k.1 x) := by
    rw [Finset.sum_range_succ, fN_n, mul_zero, mul_zero, add_zero]
  rw [h2, Ssum n i.1 i.2 (fun x => (-1 : ℚ) ^ x * fN n k.1 x)]
  have hsk := sgn_sq k.1
  by_cases hi : i.1 + 1 = n
  · rw [if_pos hi]
    have e1 : n - 1 - i.1 = 0 := by omega
    have e2 : n - i.1 = 1 := by omega
    rw [e1, e2]
    have hf := fN_0 n k.1 k.2
    simp only [pow_zero, pow_one]
    by_cases hk : k.1 + 1 = n
    · rw [if_pos hk] at hf
      rw [if_pos (Fin.ext (by omega))]
      have es : (-1 : ℚ) ^ n = -(-1 : ℚ) ^ k.1 := by
        calc (-1 : ℚ) ^ n = (-1 : ℚ) ^ (k.1 + 1) := congrArg (fun m => (-1 : ℚ) ^ m) hk.symm
          _ = -(-1 : ℚ) ^ k.1 := by ring
      rw [es]
      linear_combination (-((-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ k.1)) * hf + hsk
    · rw [if_neg hk] at hf
      rw [if_neg (fun h => hk (by have := congrArg Fin.val h; omega))]
      linear_combination ((-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ n) * hf
  · rw [if_neg hi]
    obtain ⟨y, hy⟩ : ∃ y, n - 2 - i.1 = y := ⟨_, rfl⟩
    have e1 : n - 1 - i.1 = y + 1 := by omega
    have e2 : n - i.1 = y + 2 := by omega
    rw [hy, e1, e2]
    have hf := fN_a n k.1 y
    have hsy := sgn_sq y
    simp only [pow_succ]
    by_cases hk : y + k.1 + 2 = n
    · rw [if_pos hk] at hf
      rw [if_pos (Fin.ext (by omega))]
      have es : (-1 : ℚ) ^ n = (-1 : ℚ) ^ y * (-1 : ℚ) ^ k.1 := by
        calc (-1 : ℚ) ^ n = (-1 : ℚ) ^ (y + k.1 + 2) := congrArg (fun m => (-1 : ℚ) ^ m) hk.symm
          _ = (-1 : ℚ) ^ y * (-1 : ℚ) ^ k.1 := by ring
      rw [es]
      linear_combination (-((-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ y * (-1 : ℚ) ^ y)) * hf +
        ((-1 : ℚ) ^ y * (-1 : ℚ) ^ y) * hsk + hsy
    · rw [if_neg hk] at hf
      rw [if_neg (fun h => hk (by have := congrArg Fin.val h; omega))]
      linear_combination (-((-1 : ℚ) ^ k.1 * (-1 : ℚ) ^ n * (-1 : ℚ) ^ y)) * hf

theorem cp_basis (n : ℕ) (c : Fin n → ℚ) (s : Fin n) :
    cotangentPairing n c (stdBasis n s) = ∑ i : Fin n, c i * cotangentEntry n i s := by
  unfold cotangentPairing
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [stdBasis]

theorem bracket (n : ℕ) (h1 : n - 1 < n) (h2 : n - 2 < n) (hn : 2 ≤ n) (i : Fin n) :
    zeroSectionWeight n i + 2 * cotangentEntry n i ⟨n - 1, h1⟩ + cotangentEntry n i ⟨n - 2, h2⟩ =
      if i.1 = 0 then 1 else 0 := by
  rcases i with ⟨_ | _ | m, hi⟩
  · unfold zeroSectionWeight cotangentEntry
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    norm_num
  · unfold zeroSectionWeight cotangentEntry
    dsimp only
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have e1 : 0 + 1 + (n - 1) - n = 0 := by omega
    rw [e1]
    norm_num
  · unfold zeroSectionWeight cotangentEntry
    dsimp only
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    have e1 : m + 1 + 1 + (n - 1) - n = m + 1 := by omega
    have e2 : m + 1 + 1 + (n - 2) - n = m := by omega
    rw [e1, e2]
    push_cast
    ring

theorem part4a (n : ℕ) (h0 : 0 < n) (h1 : n - 1 < n) (h2 : n - 2 < n) (hn : 2 ≤ n)
    (c : Fin n → ℚ) :
    c ⟨0, h0⟩ = zeroSectionPairing n c + 2 * cotangentPairing n c (stdBasis n ⟨n - 1, h1⟩) +
      cotangentPairing n c (stdBasis n ⟨n - 2, h2⟩) := by
  rw [cp_basis, cp_basis]
  unfold zeroSectionPairing
  have e : (∑ i : Fin n, zeroSectionWeight n i * c i) +
      2 * (∑ i : Fin n, c i * cotangentEntry n i ⟨n - 1, h1⟩) +
      (∑ i : Fin n, c i * cotangentEntry n i ⟨n - 2, h2⟩) =
      ∑ i : Fin n, c i * (if i.1 = 0 then 1 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← bracket n h1 h2 hn i]
    ring
  rw [e, Finset.sum_eq_single (⟨0, h0⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem part1 (n : ℕ) (hn : 2 ≤ n) (h1 : n - 1 < n) :
    cotangentPairing n (stdBasis n ⟨n - 1, h1⟩) (stdBasis n ⟨n - 1, h1⟩) ≠
      cotangentPairing n (gkzDual n (stdBasis n ⟨n - 1, h1⟩))
        (gkzDual n (stdBasis n ⟨n - 1, h1⟩)) ∧
    zeroSectionPairing n (stdBasis n ⟨n - 1, h1⟩) ≠
      zeroSectionPairing n (gkzDual n (stdBasis n ⟨n - 1, h1⟩)) := by
  have h0 : 0 < n := by omega
  have hd : gkzDual n (stdBasis n ⟨n - 1, h1⟩) = stdBasis n ⟨0, h0⟩ := by
    funext i
    have hi := i.2
    simp only [gkzDual, stdBasis, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hcp : ∀ r s : Fin n, cotangentPairing n (stdBasis n r) (stdBasis n s) =
      cotangentEntry n r s := by
    intro r s
    rw [cp_basis]
    simp [stdBasis]
  have hzs : ∀ r : Fin n, zeroSectionPairing n (stdBasis n r) = zeroSectionWeight n r := by
    intro r
    simp [zeroSectionPairing, stdBasis]
  rw [hd, hcp, hcp, hzs, hzs]
  constructor
  · have ea : cotangentEntry n ⟨n - 1, h1⟩ ⟨n - 1, h1⟩ =
        (-1 : ℚ) ^ (n - 1 + (n - 1) - n) * ((n - 1 + (n - 1) - n + 1 : ℕ) : ℚ) :=
      if_pos (by show n ≤ n - 1 + (n - 1); omega)
    have eb : cotangentEntry n ⟨0, h0⟩ ⟨0, h0⟩ = 0 :=
      if_neg (by show ¬ n ≤ 0 + 0; omega)
    rw [ea, eb]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))
  · have ea : zeroSectionWeight n ⟨n - 1, h1⟩ = (-1 : ℚ) ^ (n - 1) * ((n - 1 + 1 : ℕ) : ℚ) := rfl
    have eb : zeroSectionWeight n ⟨0, h0⟩ = 1 := by simp [zeroSectionWeight]
    rw [ea, eb]
    have hN : (2 : ℚ) ≤ ((n - 1 + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ n - 1 + 1)
    intro h
    rcases neg_one_pow_eq_or ℚ (n - 1) with e | e <;> rw [e] at h <;> linarith

end OMA.P_mo_177921

open OMA.S_mo_177921 OMA.P_mo_177921 in
/-- The Plücker matrix has a signed closed form (a ramp minus a rank-one term) that is visibly invariant under index reversal; the inverse identity reduces to the second difference of the ramp; the degree formula is a three-term telescoping identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_177921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact part1 n hn _
  · intro n c d _
    exact part2 n c d
  · intro n _
    exact ⟨inv_left n, mul_eq_one_comm.mp (inv_left n)⟩
  · intro n hn c
    exact part4a n _ _ _ hn c
  · intro c d δ κ h1 h2
    have e : zeroSectionPairing 2 c = c 0 - 2 * c 1 := by
      norm_num [zeroSectionPairing, zeroSectionWeight, Fin.sum_univ_two]
      ring
    have h1' : c 1 = d := h1
    show c 0 = d * (d - 1) - 2 * δ - 3 * κ
    rw [e] at h2
    linear_combination h2 + 2 * h1'
