import OMAStatements.S_mo_510687
import Mathlib.Tactic

namespace OMA.P_mo_510687
open OMA.S_mo_510687

theorem allLt_iff (m : Nat) (f : Nat → Bool) : boolAllLt m f = true ↔ ∀ v, v < m → f v = true := by
  induction m with
  | zero => simp [boolAllLt]
  | succ k ih =>
    simp only [boolAllLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
      · exact h1 v h
      · subst h; exact h2
    · intro h
      exact ⟨fun v hv => h v (by omega), h k (by omega)⟩

theorem anyLt_iff (m : Nat) (f : Nat → Bool) : boolAnyLt m f = true ↔ ∃ v, v < m ∧ f v = true := by
  induction m with
  | zero => simp [boolAnyLt]
  | succ k ih =>
    simp only [boolAnyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨v, hv, h⟩ | h)
      · exact ⟨v, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨v, hv, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h' | h'
      · exact Or.inl ⟨v, h', h⟩
      · subst h'; exact Or.inr h

theorem minmul (x c n : Nat) : min (min x n * c) n = min (x * c) n := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp
  · rcases le_total x n with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have h1 : n ≤ n * c := Nat.le_mul_of_pos_right n hc
      have h2 : n * c ≤ x * c := Nat.mul_le_mul_right c h
      omega

theorem termStab (env : Nat → Nat) (t : ArithTerm) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalTermFin n env t = evalTermNat env t := by
  induction t with
  | var i => exact ⟨env i, fun n hn => by simp [evalTermFin, evalTermNat]; omega⟩
  | zero => exact ⟨0, fun n _ => rfl⟩
  | one => exact ⟨1, fun n hn => by simp [evalTermFin, evalTermNat]; omega⟩
  | add s t ihs iht =>
    obtain ⟨N1, h1⟩ := ihs
    obtain ⟨N2, h2⟩ := iht
    refine ⟨N1 + N2 + (evalTermNat env s + evalTermNat env t), fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat, truncAdd]
    rw [h1 n (by omega), h2 n (by omega)]
    omega
  | mul s t ihs iht =>
    obtain ⟨N1, h1⟩ := ihs
    obtain ⟨N2, h2⟩ := iht
    refine ⟨N1 + N2 + (evalTermNat env s * evalTermNat env t), fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat, truncMul]
    rw [h1 n (by omega), h2 n (by omega)]
    omega

theorem delta0 (φ : ArithForm) : IsDelta0 φ → ∀ env : Nat → Nat,
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (satFin n env φ = true ↔ satNat env φ) := by
  induction φ with
  | eq s t =>
    intro _ env
    obtain ⟨N1, h1⟩ := termStab env s
    obtain ⟨N2, h2⟩ := termStab env t
    refine ⟨N1 + N2, fun n hn => ?_⟩
    simp only [satFin, satNat, decide_eq_true_eq]
    rw [h1 n (by omega), h2 n (by omega)]
  | lt s t =>
    intro _ env
    obtain ⟨N1, h1⟩ := termStab env s
    obtain ⟨N2, h2⟩ := termStab env t
    refine ⟨N1 + N2, fun n hn => ?_⟩
    simp only [satFin, satNat, decide_eq_true_eq]
    rw [h1 n (by omega), h2 n (by omega)]
  | not φ ih =>
    intro hd env
    obtain ⟨N, h⟩ := ih hd env
    refine ⟨N, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.not_eq_true']
    rw [← h n hn]
    simp
  | and φ ψ ih1 ih2 =>
    intro hd env
    obtain ⟨N1, h1⟩ := ih1 hd.1 env
    obtain ⟨N2, h2⟩ := ih2 hd.2 env
    refine ⟨N1 + N2, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.and_eq_true]
    rw [h1 n (by omega), h2 n (by omega)]
  | imp φ ψ ih1 ih2 =>
    intro hd env
    obtain ⟨N1, h1⟩ := ih1 hd.1 env
    obtain ⟨N2, h2⟩ := ih2 hd.2 env
    refine ⟨N1 + N2, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.or_eq_true, Bool.not_eq_true']
    rw [← h1 n (by omega), ← h2 n (by omega)]
    cases satFin n env φ <;> simp
  | ball x b body ih =>
    intro hd env
    obtain ⟨Nb, hb⟩ := termStab env b
    choose Nf hNf using fun v => ih hd (updateEnv env x v)
    refine ⟨Nb + ∑ v ∈ Finset.range (evalTermNat env b), Nf v, fun n hn => ?_⟩
    simp only [satFin, satNat]
    rw [hb n (by omega), allLt_iff]
    apply forall_congr'; intro v
    constructor
    · intro h hv
      have hle : Nf v ≤ ∑ v ∈ Finset.range (evalTermNat env b), Nf v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
      exact (hNf v n (by omega)).mp (h hv)
    · intro h hv
      have hle : Nf v ≤ ∑ v ∈ Finset.range (evalTermNat env b), Nf v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
      exact (hNf v n (by omega)).mpr (h hv)
  | bex x b body ih =>
    intro hd env
    obtain ⟨Nb, hb⟩ := termStab env b
    choose Nf hNf using fun v => ih hd (updateEnv env x v)
    refine ⟨Nb + ∑ v ∈ Finset.range (evalTermNat env b), Nf v, fun n hn => ?_⟩
    simp only [satFin, satNat]
    rw [hb n (by omega), anyLt_iff]
    apply exists_congr; intro v
    constructor
    · rintro ⟨hv, h⟩
      have hle : Nf v ≤ ∑ v ∈ Finset.range (evalTermNat env b), Nf v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
      exact ⟨hv, (hNf v n (by omega)).mp h⟩
    · rintro ⟨hv, h⟩
      have hle : Nf v ≤ ∑ v ∈ Finset.range (evalTermNat env b), Nf v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
      exact ⟨hv, (hNf v n (by omega)).mpr h⟩
  | all x body _ => intro hd; exact absurd hd id
  | ex x body _ => intro hd; exact absurd hd id

end OMA.P_mo_510687

open OMA.S_mo_510687 OMA.P_mo_510687 in
/-- Elementary min-arithmetic for the truncated laws, induction on k for the schema, term stabilization and Δ₀ transfer by structural induction (taking a finite sum of thresholds over bounded quantifiers), and direct threshold arguments for the Σ₁/Π₁ and closure claims. -/
theorem OMA.solution : type_of% @OMA.S_mo_510687.main := by
  refine ⟨?_, ?_, ?_, fun t env => termStab env t, delta0, ?_, ?_, ?_, ?_⟩
  · intro n a b c ha hb hc
    simp only [truncAdd, truncMul]
    refine ⟨by omega, by omega, by omega, by omega, by rw [Nat.mul_comm], ?_, by simp,
      fun _ => by simp; omega, ?_⟩
    · rw [minmul, Nat.mul_comm a (min (b * c) n), minmul, Nat.mul_assoc, Nat.mul_comm (b * c) a]
    · rw [Nat.mul_comm a (min (b + c) n), minmul, Nat.add_mul, Nat.mul_comm b a, Nat.mul_comm c a]
      omega
  · refine ⟨fun n => ?_, ?_⟩
    · simp only [satFin, anyLt_iff, allLt_iff]
      refine ⟨n, by omega, fun w hw => ?_⟩
      simp [evalTermFin, updateEnv, truncAdd]
    · simp only [satNat, evalTermNat, updateEnv]
      rintro ⟨v, hv⟩
      have := hv 1
      simp at this
  · intro n x env φ h0 hstep k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have := hstep k (by omega) (ih (by omega))
      have e : truncAdd n k 1 = k + 1 := by simp [truncAdd]; omega
      rwa [e] at this
  · intro x ψ hd ⟨v, hv⟩
    obtain ⟨N, hN⟩ := delta0 ψ hd (updateEnv (fun _ => 0) x v)
    refine ⟨N + v, fun n hn => ?_⟩
    simp only [satFin, anyLt_iff]
    exact ⟨v, by omega, (hN n (by omega)).mpr hv⟩
  · intro x ψ hd ⟨N, hN⟩ v
    obtain ⟨N', hN'⟩ := delta0 ψ hd (updateEnv (fun _ => 0) x v)
    have h := hN (N + N' + v) (by omega)
    simp only [satFin, allLt_iff] at h
    exact (hN' (N + N' + v) (by omega)).mp (h v (by omega))
  · refine ⟨?_, fun n => ?_⟩
    · simp only [satNat, evalTermNat, updateEnv]
      intro v; simp
    · rw [Bool.eq_false_iff]
      intro h
      simp only [satFin, allLt_iff] at h
      have := h n (by omega)
      simp [evalTermFin, updateEnv, truncAdd] at this
  · intro φ ψ
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨N1, h1⟩, ⟨N2, h2⟩⟩
      have a := h1 (N1 + N2) (by omega)
      have b := h2 (N1 + N2) (by omega)
      simp only [satFin] at b
      rw [a] at b
      simp at b
    · rintro ⟨N1, h1⟩ ⟨N2, h2⟩
      refine ⟨N1 + N2, fun n hn => ?_⟩
      have a := h1 n (by omega)
      have b := h2 n (by omega)
      simp only [satFin] at a
      rw [b] at a
      simpa using a
    · constructor
      · rintro ⟨N, h⟩
        refine ⟨⟨N, fun n hn => ?_⟩, ⟨N, fun n hn => ?_⟩⟩
        · have := h n hn; simp only [satFin, Bool.and_eq_true] at this; exact this.1
        · have := h n hn; simp only [satFin, Bool.and_eq_true] at this; exact this.2
      · rintro ⟨⟨N1, h1⟩, ⟨N2, h2⟩⟩
        refine ⟨N1 + N2, fun n hn => ?_⟩
        simp only [satFin, Bool.and_eq_true]
        exact ⟨h1 n (by omega), h2 n (by omega)⟩
