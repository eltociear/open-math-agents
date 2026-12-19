import OMAStatements.S_mo_199110
import Mathlib
namespace OMA.P_mo_199110
def nk {K : Type} [Lean.Grind.Field K] : ℕ → K
  | 0 => 0
  | k + 1 => nk k + 1
theorem nk_add {K : Type} [Lean.Grind.Field K] (a b : ℕ) : (nk (a + b) : K) = nk a + nk b := by
  induction b with
  | zero => simp only [Nat.add_zero, nk]; grind
  | succ b ih => rw [← Nat.add_assoc]; simp only [nk]; rw [ih]; grind
end OMA.P_mo_199110
/-- If f were onto, a torsion lift x0 gives c = n*x0 with all multiples k*c in the finite kernel; pigeonhole yields a positive N with N = 0 in K, so every N-fold multiple vanishes, contradicting the last hypothesis. -/
theorem OMA.solution : type_of% @OMA.S_mo_199110.main := by
  intro K E _ add e f hf0 hadd hid hker htor hnot hsurj
  have rep_f : ∀ x : K, ∀ k : ℕ, OMA.S_mo_199110.rep add e (f x) k = f ((OMA.P_mo_199110.nk k : K) * x) := by
    intro x k
    induction k with
    | zero =>
      simp only [OMA.S_mo_199110.rep, OMA.P_mo_199110.nk]
      rw [← hf0]; congr 1; grind
    | succ k ih =>
      simp only [OMA.S_mo_199110.rep, OMA.P_mo_199110.nk]
      rw [ih, ← hadd]; congr 1; grind
  have rep_e : ∀ k : ℕ, OMA.S_mo_199110.rep add e e k = e := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [OMA.S_mo_199110.rep]; rw [ih, hid]
  have key : ∃ N : ℕ, 0 < N ∧ (OMA.P_mo_199110.nk N : K) = 0 := by
    obtain ⟨a, n, hae, hn, hrep⟩ := htor
    obtain ⟨x0, rfl⟩ := hsurj a
    rcases hker with hall | ⟨l, hl⟩
    · exact absurd (hall x0) hae
    · have hc : f ((OMA.P_mo_199110.nk n : K) * x0) = e := by rw [← rep_f]; exact hrep
      have hmul : ∀ k : ℕ, f ((OMA.P_mo_199110.nk k : K) * ((OMA.P_mo_199110.nk n : K) * x0)) = e := by
        intro k; rw [← rep_f, hc, rep_e]
      by_contra hno
      have hno' : ∀ N : ℕ, 0 < N → (OMA.P_mo_199110.nk N : K) ≠ 0 := fun N hN h => hno ⟨N, hN, h⟩
      have hx0 : x0 ≠ 0 := by
        rintro rfl; exact hae hf0
      have hnK : (OMA.P_mo_199110.nk n : K) ≠ 0 := hno' n hn
      have hcne : (OMA.P_mo_199110.nk n : K) * x0 ≠ 0 := by grind
      have hinj : Function.Injective (fun k : ℕ => (OMA.P_mo_199110.nk k : K) * ((OMA.P_mo_199110.nk n : K) * x0)) := by
        intro k1 k2 h
        simp only at h
        rcases Nat.lt_trichotomy k1 k2 with h12 | h12 | h12
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h12
          have hd := hno' (d + 1) (Nat.succ_pos d)
          exfalso
          have : (OMA.P_mo_199110.nk (d + 1) : K) * ((OMA.P_mo_199110.nk n : K) * x0) = 0 := by
            have h' : (OMA.P_mo_199110.nk (k1 + d + 1) : K) = OMA.P_mo_199110.nk k1 + OMA.P_mo_199110.nk (d + 1) := by
              rw [Nat.add_assoc, OMA.P_mo_199110.nk_add]
            rw [h'] at h; grind
          grind
        · exact h12
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h12
          have hd := hno' (d + 1) (Nat.succ_pos d)
          exfalso
          have : (OMA.P_mo_199110.nk (d + 1) : K) * ((OMA.P_mo_199110.nk n : K) * x0) = 0 := by
            have h' : (OMA.P_mo_199110.nk (k2 + d + 1) : K) = OMA.P_mo_199110.nk k2 + OMA.P_mo_199110.nk (d + 1) := by
              rw [Nat.add_assoc, OMA.P_mo_199110.nk_add]
            rw [h'] at h; grind
          grind
      have hnd : ((List.range (l.length + 1)).map (fun k : ℕ => (OMA.P_mo_199110.nk k : K) * ((OMA.P_mo_199110.nk n : K) * x0))).Nodup :=
        List.Nodup.map hinj List.nodup_range
      have hsub : ((List.range (l.length + 1)).map (fun k : ℕ => (OMA.P_mo_199110.nk k : K) * ((OMA.P_mo_199110.nk n : K) * x0))) ⊆ l := by
        intro y hy
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
        exact hl _ (hmul k)
      have := (List.subperm_of_subset hnd hsub).length_le
      simp at this
  obtain ⟨N, hN, hN0⟩ := key
  obtain ⟨b, hb⟩ := hnot N hN
  obtain ⟨y, rfl⟩ := hsurj b
  apply hb
  rw [rep_f, hN0, ← hf0]
  congr 1
  grind
