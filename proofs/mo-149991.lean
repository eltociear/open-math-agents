import OMAStatements.S_mo_149991
import Mathlib.Tactic

namespace OMA.P_mo_149991
open OMA.S_mo_149991

theorem sumUpTo_eq (F : Nat → Nat) (n : Nat) :
    sumUpTo F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]

theorem sumUpToZ_eq (F : Nat → Int) (n : Nat) :
    sumUpToZ F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpToZ]
  | succ n ih => rw [sumUpToZ, ih, Finset.sum_range_succ _ (n + 1)]

theorem hasse_mul (p : Nat) (hp : 0 < p) (f : Nat → Nat) (n : Nat) :
    mulSeries p (hasseQ p) f n = f n % p := by
  unfold mulSeries
  rw [sumUpTo_eq, Finset.sum_eq_single 0]
  · simp only [hasseQ, ↓reduceIte, Nat.sub_zero]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul]
  · intro b _ hb; simp [hasseQ, hb]
  · intro h; simp at h

theorem proj (p : Nat) (hp : 0 < p) (f g : Nat → Nat) (n : Nat) :
    Up p (mulSeries p f (Vp p g)) n = mulSeries p (Up p f) g n := by
  unfold Up mulSeries
  simp only [Nat.mod_mod]
  rw [sumUpTo_eq, sumUpTo_eq]
  have key : ∑ k ∈ Finset.range (p * n + 1), f k * Vp p g (p * n - k)
      = ∑ j ∈ Finset.range (n + 1), f (p * j) * (g (n - j) % p) := by
    have hinj : Set.InjOn (fun j => p * j) (Finset.range (n + 1) : Set Nat) := by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    have e2 : ∑ j ∈ Finset.range (n + 1), f (p * j) * (g (n - j) % p)
        = ∑ j ∈ Finset.range (n + 1), (fun k => f k * Vp p g (p * n - k)) (p * j) := by
      symm
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      beta_reduce
      unfold Vp
      rw [← Nat.mul_sub, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ hp]
    rw [e2]
    refine Eq.trans ?_ (Finset.sum_image (f := fun k => f k * Vp p g (p * n - k)) hinj)
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
      obtain ⟨j, hj, rfl⟩ := hk
      have : p * j ≤ p * n := Nat.mul_le_mul_left p (by omega)
      omega
    · intro k hk hk2
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk hk2
      unfold Vp
      rw [if_neg, Nat.mul_zero]
      intro hmod
      have h1 : p ∣ p * n - k := Nat.dvd_of_mod_eq_zero hmod
      have h2 : p ∣ k := by
        have h3 : p ∣ p * n := Dvd.intro n rfl
        have := Nat.dvd_sub h3 h1
        rwa [Nat.sub_sub_self (by omega)] at this
      obtain ⟨j, rfl⟩ := h2
      have : j ≤ n := by
        by_contra hc
        have : p * (n + 1) ≤ p * j := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_succ] at this
        omega
      exact hk2 j (by omega) rfl
  rw [key, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_mod, Nat.mod_mod]
  conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]

def Qf (A H : Nat → Int) (u : Int) : Nat → Int
  | m => u * (H (m + 1) - ∑ i : Fin m, A (i + 2) * Qf A H u (m - 1 - i))
decreasing_by all_goals (have := i.2; omega)

theorem part4 (p : Nat) (A H : Nat → Int) (hA0 : A 0 % (p : Int) = 0)
    (hu : ∃ u : Int, (u * A 1) % (p : Int) = 1 % (p : Int)) :
    (∃ Q : Nat → Int, ∀ n : Nat, mulSeriesZ p A Q n = H n % (p : Int)) ↔
       H 0 % (p : Int) = 0 := by
  have dA0 : (p : Int) ∣ A 0 := Int.dvd_of_emod_eq_zero hA0
  constructor
  · rintro ⟨Q, hQ⟩
    have := hQ 0
    unfold mulSeriesZ at this
    rw [sumUpToZ_eq] at this
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self] at this
    rw [← this]
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left dA0 _)
  · intro hH0
    obtain ⟨u, hu⟩ := hu
    have du : (p : Int) ∣ 1 - u * A 1 := (Int.ModEq.dvd hu)
    refine ⟨Qf A H u, fun n => ?_⟩
    unfold mulSeriesZ
    rw [sumUpToZ_eq]
    cases n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, hH0]
      exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left dA0 _)
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hQ : Qf A H u m = u * (H (m + 1) - ∑ i ∈ Finset.range m, A (i + 2) * Qf A H u (m - 1 - i)) := by
        rw [Qf, Fin.sum_univ_eq_sum_range (fun i => A (i + 2) * Qf A H u (m - 1 - i))]
      have hS : ∑ i ∈ Finset.range m, A (i + 1 + 1) * Qf A H u (m + 1 - (i + 1 + 1))
          = ∑ i ∈ Finset.range m, A (i + 2) * Qf A H u (m - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        omega
      rw [hS]
      simp only [zero_add, Nat.sub_zero, Nat.add_sub_cancel]
      rw [hQ]
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.2
      set S := ∑ i ∈ Finset.range m, A (i + 2) * Qf A H u (m - 1 - i)
      have e : S + A 1 * (u * (H (m + 1) - S)) + A 0 * Qf A H u (m + 1) - H (m + 1)
          = -((1 - u * A 1) * (H (m + 1) - S)) + A 0 * Qf A H u (m + 1) := by ring
      rw [e]
      exact dvd_add (dvd_neg.2 (dvd_mul_of_dvd_left du _)) (dvd_mul_of_dvd_left dA0 _)

end OMA.P_mo_149991

/-- Coefficient bookkeeping: `U_p ∘ V_p`, the Hasse series and `θ` act termwise; the projection
formula reindexes the convolution over multiples of `p`; part 4 builds `Q` recursively using the
unit `A 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_149991.main := by
  open OMA.S_mo_149991 OMA.P_mo_149991 in
  refine ⟨fun p hp f n => ⟨?_, hasse_mul p hp f n, ?_, ?_, ?_⟩, proj, ?_,
    fun p _ A H hA0 hu => part4 p A H hA0 hu⟩
  · simp [Up, Vp, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp]
  · simp only [Up]; rw [hasse_mul p hp, Nat.mod_mod]
  · unfold thetaOp Vp
    split_ifs with h
    · exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
    · simp
  · simp [Up, thetaOp, Nat.mul_assoc, Nat.mul_mod_right]
  · intro p hp f df n
    simp only [Up]; rw [hasse_mul p hp, Nat.mod_mod]
