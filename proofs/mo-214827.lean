import OMAStatements.S_mo_214827
namespace OMA.P_mo_214827
open OMA.S_mo_214827

theorem mono {R : Type} [CommRing R] (u v s r : R) (hu : u = (v*r+2)*r) (hsr : s*r = 1)
    (z : ℤ) (a b c : ℕ) :
    ∃ x ∈ Subring.closure ({u,s} : Set R), ∃ y ∈ Subring.closure ({v,r} : Set R),
      (z : R) * u^a * s^b * r^c = x - y := by
  have huA : u ∈ Subring.closure ({u,s} : Set R) := Subring.subset_closure (by simp)
  have hsA : s ∈ Subring.closure ({u,s} : Set R) := Subring.subset_closure (by simp)
  have hvB : v ∈ Subring.closure ({v,r} : Set R) := Subring.subset_closure (by simp)
  have hrB : r ∈ Subring.closure ({v,r} : Set R) := Subring.subset_closure (by simp)
  rcases le_or_gt c b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨(z : R) * u^a * s^k, ?_, 0, zero_mem _, ?_⟩
    · exact mul_mem (mul_mem (intCast_mem _ z) (pow_mem huA a)) (pow_mem hsA k)
    · have : s^(c+k) * r^c = s^k := by
        rw [pow_add, mul_comm (s^c), mul_assoc, ← mul_pow, hsr, one_pow, mul_one]
      rw [sub_zero, mul_assoc _ (s^(c+k)), this]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have huB : u ∈ Subring.closure ({v,r} : Set R) := by
      rw [hu]; exact mul_mem (add_mem (mul_mem hvB hrB) (by
        have := intCast_mem (Subring.closure ({v,r} : Set R)) 2; simpa using this)) hrB
    refine ⟨0, zero_mem _, -((z : R) * u^a * r^(k+1)), neg_mem ?_, ?_⟩
    · exact mul_mem (mul_mem (intCast_mem _ z) (pow_mem huB a)) (pow_mem hrB _)
    · have : s^b * r^(b+k+1) = r^(k+1) := by
        rw [add_assoc, pow_add, ← mul_assoc, ← mul_pow, hsr, one_pow, one_mul]
      rw [zero_sub, neg_neg, mul_assoc _ (s^b), this]

end OMA.P_mo_214827

/-- Ring identities for the incidence charts, monomial-by-monomial Čech splitting, and a support split of Laurent series over ZMod 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  open OMA.S_mo_214827 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v t s r
    constructor
    · constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by linear_combination h2, by linear_combination h3 + s * h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [h2, h1]; ring, by rw [h1]; ring, by rw [h2, h1]; ring⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by linear_combination -h3, by linear_combination -h2 - r * h3⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [h2, h1]; ring, by rw [h2, h1]; ring, by rw [h1]; ring⟩
  · intro R _ u v t h hh huv
    refine ⟨by linear_combination hh, ?_, ?_, ?_⟩
    · intro k hk
      exact ⟨huv, by linear_combination u * hk, by linear_combination k * huv + (t-2) * hk⟩
    · intro k hk
      exact ⟨huv, by linear_combination (-k) * huv - t * hk, by linear_combination (-v) * hk⟩
    · rintro a b c d ⟨-, h2, h3⟩ ⟨-, h5, h6⟩
      linear_combination h * (d * h2 - b * h5) - h * (c * h3 - a * h6) - (a*d - b*c) * hh
  · intro R _ u v t s r hinc hsr c
    obtain ⟨h1, h2, h3⟩ := hinc
    have hu : u = (v*r+2)*r := by linear_combination (-r^2) * h3 + (-(t-2)*r - u) * hsr - r * h2
    unfold chart Finsupp.sum
    apply Finset.sum_induction _ (fun w => ∃ x ∈ Subring.closure ({u,s} : Set R),
        ∃ y ∈ Subring.closure ({v,r} : Set R), w = x - y)
    · rintro _ _ ⟨x1, hx1, y1, hy1, rfl⟩ ⟨x2, hx2, y2, hy2, rfl⟩
      exact ⟨x1 + x2, add_mem hx1 hx2, y1 + y2, add_mem hy1 hy2, by ring⟩
    · exact ⟨0, zero_mem _, 0, zero_mem _, by ring⟩
    · intro n _
      exact OMA.P_mo_214827.mono u v s r hu hsr _ _ _ _
  · intro R _ _ a b
    have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
    refine ⟨by ring, by ring, ?_⟩
    linear_combination b * h2
  · refine ⟨Finsupp.single 0 1, ?_, ?_⟩
    · intro i hi
      rw [Finsupp.single_apply, if_neg (by omega)]
    · simp
  · intro f
    refine ⟨f.filter (fun i => 0 ≤ i), -(f.filter (fun i => ¬ 0 ≤ i)), ?_, ?_, ?_⟩
    · intro i hi
      rw [Finsupp.filter_apply, if_neg (by omega)]
    · intro i hi
      rw [Finsupp.neg_apply, Finsupp.filter_apply, if_neg (by omega), neg_zero]
    · rw [sub_neg_eq_add, Finsupp.filter_add_filter_not]
  · intro x y hx hy hxy
    have hxy' : x = y := sub_eq_zero.mp hxy
    constructor
    · ext i
      rcases lt_or_ge i 0 with h | h
      · exact hx i h
      · rw [hxy']; exact hy i h
    · ext i
      rcases lt_or_ge i 0 with h | h
      · rw [← hxy']; exact hx i h
      · exact hy i h
