import OMAStatements.S_mo_434068
import Mathlib

namespace OMA.P_mo_434068
open OMA.S_mo_434068

theorem intSum_congr (g g' : Nat → Int) (L : Nat) (h : ∀ s, s < L → g s = g' s) :
    intSum g L = intSum g' L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun s hs => h s (by omega)), h n (by omega)]

theorem intSum_eq (g : Nat → Int) (L : Nat) : intSum g L = ∑ s ∈ Finset.range L, g s := by
  induction L with
  | zero => rfl
  | succ n ih => simp only [intSum, Finset.sum_range_succ, ih]

theorem altOne_succ (L : Nat) : altOne (L + 1) = -altOne L := by
  unfold altOne
  split_ifs <;> omega

theorem tele (j a : Nat) (L : Nat) :
    intSum (fun s => altOne s * ((if j = a + s then 1 else 0) + (if j = a + s + 1 then 1 else 0))) L
      = (if j = a then 1 else 0) - altOne L * (if j = a + L then 1 else 0) := by
  induction L with
  | zero => simp [intSum, altOne]
  | succ L ih =>
    simp only [intSum]
    rw [ih, altOne_succ]
    have e : a + (L + 1) = a + L + 1 := by omega
    rw [e]
    ring

end OMA.P_mo_434068

/-- Index case analysis for the sl2 actions and shift maps, a parity argument on coordinate sums, and telescoping of the alternating chain sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_434068.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p lam v ⟨i, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases i with _ | i
      · simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct]
        split_ifs
        · exact ⟨0, by ring⟩
        · obtain rfl : p = 1 := by omega
          exact ⟨-lam * v ⟨0, hi⟩, by push_cast; ring⟩
      · simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct]
        split_ifs
        · exact ⟨0, by ring⟩
        · obtain rfl : p = i + 2 := by omega
          exact ⟨-(lam - (i + 1)) * v ⟨i + 1, hi⟩, by push_cast; ring⟩
    all_goals
      rcases i with _ | i
      all_goals
        simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct]
        try split_ifs
        all_goals exact ⟨0, by ring⟩
  · intro p r hr1 hr2 lam lam'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro w ⟨i, hi⟩
      rcases Nat.lt_or_ge i r with h | h
      · refine ⟨?_, ?_, ?_⟩
        all_goals
          simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct, OMA.S_mo_434068.d1Map, lam, lam']
          try split_ifs
          all_goals first
            | (exfalso; omega)
            | rfl
            | (refine ⟨0, ?_⟩; ring1)
            | (obtain rfl : r = i + 1 := by omega
               simp; try ring1)
            | skip
        all_goals done
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : r + t + 1 - r = t + 1 := by omega
        have e2 : r + t - 1 - r = t - 1 := by omega
        refine ⟨?_, ?_, ?_⟩
        all_goals
          simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct, OMA.S_mo_434068.d1Map, lam, lam', e1, e2]
          try split_ifs
          all_goals first
            | (exfalso; omega)
            | rfl
            | (refine ⟨0, ?_⟩; ring1)
            | (rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; ring_nf; simp; done)
            | (obtain rfl : p = r + t + 1 := by omega
               push_cast; refine ⟨0, ?_⟩; ring1)
            | skip
        all_goals done
    · rintro v ⟨j, hj⟩
      rcases Nat.lt_or_ge j (p - r) with h | h
      · have hj1 : ((p - r : ℕ) : ℤ) = (p : ℤ) - r := by omega
        refine ⟨?_, ?_, ?_⟩
        all_goals
          simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct, OMA.S_mo_434068.d2Map, lam, lam']
          try split_ifs
          all_goals first
            | (exfalso; omega)
            | rfl
            | (refine ⟨0, ?_⟩; ring1)
            | (have hx : (j : ℤ) = (p : ℤ) - r - 1 := by omega
               rw [hx]; refine ⟨0, ?_⟩; ring1)
            | skip
        all_goals done
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : p - r + t + 1 - (p - r) = t + 1 := by omega
        have e2 : p - r + t - 1 - (p - r) = t - 1 := by omega
        have hc : ((p - r : ℕ) : ℤ) = (p : ℤ) - r := by omega
        refine ⟨?_, ?_, ?_⟩
        all_goals
          simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct, OMA.S_mo_434068.d2Map, lam, lam', e1, e2, hc]
          try split_ifs
          all_goals first
            | (exfalso; omega)
            | rfl
            | (refine ⟨0, ?_⟩; ring1)
            | (rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; ring_nf; simp; done)
            | (have hx : (t : ℤ) = (r : ℤ) - 1 := by omega
               rw [hx]; refine ⟨0, ?_⟩; ring1)
            | skip
        all_goals done
    · rintro v ⟨i, hi⟩
      refine ⟨?_, ?_, ?_⟩
      all_goals
        simp [OMA.S_mo_434068.eAct, OMA.S_mo_434068.fAct, OMA.S_mo_434068.hAct, OMA.S_mo_434068.projMap, lam]
        try split_ifs
        all_goals first
          | (exfalso; omega)
          | rfl
          | ring1
          | (obtain rfl : r = i + 1 := by omega
             simp; try ring1)
          | skip
      all_goals done
    · intro u
      refine ⟨fun j => if h : j.val < r then u ⟨j.val, h⟩ else 0, ?_⟩
      funext i
      simp [OMA.S_mo_434068.projMap, i.isLt]
    · intro v
      constructor
      · intro hv
        refine ⟨fun m => if h : m.val + r < p then v ⟨m.val + r, h⟩ else 0, ?_⟩
        funext ⟨i, hi⟩
        simp only [OMA.S_mo_434068.d1Map]
        split_ifs with h1 h2
        · exact congrArg v (Fin.ext (by simp; omega))
        · exfalso; omega
        · have := hv ⟨i, by omega⟩
          simp only [OMA.S_mo_434068.projMap] at this
          exact this.symm
      · rintro ⟨w, rfl⟩ ⟨i, hi⟩
        simp only [OMA.S_mo_434068.projMap, OMA.S_mo_434068.d1Map]
        rw [dif_neg (by simp; omega)]
    · intro w
      constructor
      · intro hw
        refine ⟨fun m => if h : m.val + (p - r) < p then w ⟨m.val + (p - r), h⟩ else 0, ?_⟩
        funext ⟨j, hj⟩
        simp only [OMA.S_mo_434068.d2Map]
        split_ifs with h1 h2
        · exact congrArg w (Fin.ext (by simp; omega))
        · exfalso; omega
        · have := hw ⟨j + r, by omega⟩
          simp only [OMA.S_mo_434068.d1Map] at this
          rw [dif_pos (by simp)] at this
          rw [← this]
          exact congrArg w (Fin.ext (by simp))
      · rintro ⟨v, rfl⟩ ⟨i, hi⟩
        simp only [OMA.S_mo_434068.d2Map, OMA.S_mo_434068.d1Map]
        split_ifs <;> first | rfl | (exfalso; simp at *; omega)
    · intro v
      constructor
      · intro hv
        refine ⟨fun m => if h : m.val + r < p then v ⟨m.val + r, h⟩ else 0, ?_⟩
        funext ⟨i, hi⟩
        simp only [OMA.S_mo_434068.d1Map]
        split_ifs with h1 h2
        · exact congrArg v (Fin.ext (by simp; omega))
        · exfalso; omega
        · have := hv ⟨i + (p - r), by omega⟩
          simp only [OMA.S_mo_434068.d2Map] at this
          rw [dif_pos (by simp)] at this
          rw [← this]
          exact congrArg v (Fin.ext (by simp))
      · rintro ⟨w, rfl⟩ ⟨j, hj⟩
        simp only [OMA.S_mo_434068.d2Map, OMA.S_mo_434068.d1Map]
        split_ifs <;> first | rfl | (exfalso; simp at *; omega)
  · intro n m Z k hZ ⟨c, hc⟩
    have hsum : ∀ idx, idx < m →
        (2 : Int) ∣ ∑ j ∈ Finset.range n, (if hj : j < n then Z idx ⟨j, hj⟩ else 0) := by
      intro idx hidx
      have := hZ idx hidx
      rw [OMA.P_mo_434068.intSum_eq] at this
      exact Int.dvd_of_emod_eq_zero this
    have key : ∑ j ∈ Finset.range n,
        (if hj : j < n then OMA.S_mo_434068.simpleClass n k ⟨j, hj⟩ else 0) = 1 := by
      rw [Finset.sum_eq_single k.val]
      · simp [OMA.S_mo_434068.simpleClass, k.isLt]
      · intro b _ hb
        split_ifs with h
        · simp only [OMA.S_mo_434068.simpleClass]
          rw [if_neg]
          intro h'
          exact hb (congrArg Fin.val h')
        · rfl
      · intro h; simp at h
    have key2 : ∑ j ∈ Finset.range n,
        (if hj : j < n then OMA.S_mo_434068.simpleClass n k ⟨j, hj⟩ else 0) =
        ∑ idx ∈ Finset.range m, c idx *
          ∑ j ∈ Finset.range n, (if hj : j < n then Z idx ⟨j, hj⟩ else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with hj
      · rw [← hc ⟨j, hj⟩, OMA.P_mo_434068.intSum_eq]
      · simp
    have hdvd : (2 : Int) ∣ 1 := by
      rw [← key, key2]
      exact Finset.dvd_sum (fun idx hidx =>
        dvd_mul_of_dvd_right (hsum idx (Finset.mem_range.mp hidx)) _)
    omega
  · intro n k j
    rw [OMA.P_mo_434068.intSum_congr _
      (fun s => OMA.S_mo_434068.altOne s *
        ((if j.val = k.val + s then 1 else 0) + (if j.val = k.val + s + 1 then 1 else 0))) _
      (fun s hs => by
        rw [dif_pos (by omega)]
        simp only [OMA.S_mo_434068.openChainVerma])]
    rw [OMA.P_mo_434068.tele]
    have hj := j.isLt
    have hk := k.isLt
    rw [if_neg (show j.val ≠ k.val + (n - k.val) by omega), mul_zero, sub_zero]
    simp only [OMA.S_mo_434068.simpleClass, Fin.ext_iff]
