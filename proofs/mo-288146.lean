import OMAStatements.S_mo_288146
import Mathlib

namespace OMA.P_mo_288146
open OMA.S_mo_288146

/-- Toy objects on a curve: zero, a skyscraper in degree `j`, or a local system in degree `j`. -/
inductive Ob where
  | zero : Ob
  | pt (j : ℤ) : Ob
  | ln (j : ℤ) : Ob

open Ob

def sd : Ob → ℤ → Option ℕ
  | zero, _ => none
  | pt j, i => if i = j then some 0 else none
  | ln j, i => if i = j then some 1 else none

def dl : Ob → Ob
  | zero => zero
  | pt j => pt (-j)
  | ln j => ln (-j - 2)

def sh : Ob → ℤ → Ob
  | zero, _ => zero
  | pt j, m => pt (j - m)
  | ln j, m => ln (j - m)

def ca : Ob → ℤ → Ob
  | zero, _ => zero
  | pt j, a => if a = j then pt 0 else zero
  | ln j, a => if a = j then ln 0 else zero

def tg : Ob → ℤ → Ob
  | zero, _ => zero
  | pt j, a => if a < j then pt j else zero
  | ln j, a => if a < j then ln j else zero

theorem conc (F : Ob) (hF : ∀ i : ℤ, i ≠ 0 → sd F i = none) : F = zero ∨ F = pt 0 ∨ F = ln 0 := by
  cases F with
  | zero => exact Or.inl rfl
  | pt j =>
    have hj : j = 0 := by
      by_contra hne
      have h := hF j hne
      simp [sd] at h
    subst hj
    exact Or.inr (Or.inl rfl)
  | ln j =>
    have hj : j = 0 := by
      by_contra hne
      have h := hF j hne
      simp [sd] at h
    subst hj
    exact Or.inr (Or.inr rfl)

theorem ca_self_pt (a : ℤ) : sh (ca (pt a) a) (-a) = pt a := by simp [ca, sh]

theorem ca_self_ln (a : ℤ) : sh (ca (ln a) a) (-a) = ln a := by simp [ca, sh]

theorem A1 (M : Ob) (i : ℤ) (s : ℕ) (h : sd M i = some s) : s ≤ 1 := by
  cases M with
  | zero => simp [sd] at h
  | pt j =>
    simp only [sd] at h
    split_ifs at h
    simp at h
    omega
  | ln j =>
    simp only [sd] at h
    split_ifs at h
    simp at h
    omega

theorem A2 (M : Ob) : ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → sd M i = none := by
  cases M with
  | zero => exact ⟨0, 0, fun i _ => rfl⟩
  | pt j => exact ⟨j, j, fun i hi => by simp only [sd]; rw [if_neg (by omega)]⟩
  | ln j => exact ⟨j, j, fun i hi => by simp only [sd]; rw [if_neg (by omega)]⟩

theorem A3 (M : Ob) (m i : ℤ) : sd (sh M m) i = sd M (i + m) := by
  cases M <;> simp only [sd, sh] <;> split_ifs <;> first | rfl | omega

theorem A4 (M : Ob) (i : ℤ) : sd (dl (dl M)) i = sd M i := by
  cases M <;> simp only [sd, dl] <;> split_ifs <;> first | rfl | omega

theorem A5 (M : Ob) (m i : ℤ) : sd (dl (sh M m)) i = sd (dl M) (i - m) := by
  cases M <;> simp only [sd, dl, sh] <;> split_ifs <;> first | rfl | omega

theorem A6 (M : Ob) (a i : ℤ) : sd (ca M a) i = if i = 0 then sd M a else none := by
  cases M with
  | zero => simp [sd, ca]
  | pt j =>
    by_cases h : a = j
    · simp only [ca, if_pos h, sd]
    · simp only [ca, if_neg h, sd]
      split_ifs <;> rfl
  | ln j =>
    by_cases h : a = j
    · simp only [ca, if_pos h, sd]
    · simp only [ca, if_neg h, sd]
      split_ifs <;> rfl

theorem A7 (M : Ob) (a i : ℤ) : sd (tg M a) i = if a < i then sd M i else none := by
  cases M with
  | zero => simp [sd, tg]
  | pt j =>
    by_cases h : a < j
    · simp only [tg, if_pos h, sd]
      split_ifs <;> first | rfl | omega
    · simp only [tg, if_neg h, sd]
      split_ifs <;> first | rfl | omega
  | ln j =>
    by_cases h : a < j
    · simp only [tg, if_pos h, sd]
      split_ifs <;> first | rfl | omega
    · simp only [tg, if_neg h, sd]
      split_ifs <;> first | rfl | omega

theorem A8 (F : Ob) (hF : ∀ i : ℤ, i ≠ 0 → sd F i = none) (p : ℤ) (hp : 0 < p) :
    sd (dl F) p = none := by
  rcases conc F hF with rfl | rfl | rfl
  · rfl
  · simp only [dl, sd]
    rw [if_neg (by omega)]
  · simp only [dl, sd]
    rw [if_neg (by omega)]

theorem A9 (F : Ob) (s : ℕ) (hF : ∀ i : ℤ, i ≠ 0 → sd F i = none) (h0 : sd F 0 = some s)
    (p : ℤ) (hp : p < -2 * (s : ℤ)) : sd (dl F) p = none := by
  rcases conc F hF with rfl | rfl | rfl
  · rfl
  · simp [sd] at h0
    simp only [dl, sd]
    rw [if_neg (by omega)]
  · simp [sd] at h0
    simp only [dl, sd]
    rw [if_neg (by omega)]

theorem A10 (F : Ob) (h : ∀ i : ℤ, sd F i = none) (p : ℤ) : sd (dl F) p = none := by
  cases F with
  | zero => rfl
  | pt j =>
    have h1 := h j
    simp [sd] at h1
  | ln j =>
    have h1 := h j
    simp [sd] at h1

theorem A11 (S : Ob) (hS : ∀ i : ℤ, i ≠ 0 → sd S i = none) (h0 : sd S 0 = some 0) :
    sd (dl S) 0 ≠ none := by
  rcases conc S hS with rfl | rfl | rfl
  · simp [sd] at h0
  · simp [dl, sd]
  · simp [sd] at h0

theorem A12 (M : Ob) (a i : ℤ) (hlow : ∀ j : ℤ, j < a → sd M j = none)
    (h1 : sd (dl (tg M a)) i = none) (h2 : sd (dl (sh (ca M a) (-a))) i = none) :
    sd (dl M) i = none := by
  cases M with
  | zero => rfl
  | pt j =>
    by_cases haj : a < j
    · simp only [tg, if_pos haj] at h1
      exact h1
    · have hja : a = j := by
        by_contra hne
        have h := hlow j (by omega)
        simp [sd] at h
      subst hja
      rw [ca_self_pt] at h2
      exact h2
  | ln j =>
    by_cases haj : a < j
    · simp only [tg, if_pos haj] at h1
      exact h1
    · have hja : a = j := by
        by_contra hne
        have h := hlow j (by omega)
        simp [sd] at h
      subst hja
      rw [ca_self_ln] at h2
      exact h2

theorem A13 (M : Ob) (a i : ℤ) (hlow : ∀ j : ℤ, j < a → sd M j = none)
    (h1 : sd (dl M) i = none) (_h2 : sd (dl (tg M a)) (i + 1) = none) :
    sd (dl (sh (ca M a) (-a))) i = none := by
  cases M with
  | zero => rfl
  | pt j =>
    by_cases haj : a < j
    · have e : ca (pt j) a = zero := by
        simp only [ca]
        rw [if_neg (by omega)]
      rw [e]
      rfl
    · have hja : a = j := by
        by_contra hne
        have h := hlow j (by omega)
        simp [sd] at h
      subst hja
      rw [ca_self_pt]
      exact h1
  | ln j =>
    by_cases haj : a < j
    · have e : ca (ln j) a = zero := by
        simp only [ca]
        rw [if_neg (by omega)]
      rw [e]
      rfl
    · have hja : a = j := by
        by_contra hne
        have h := hlow j (by omega)
        simp [sd] at h
      subst hja
      rw [ca_self_ln]
      exact h1

/-- The toy model of constructible complexes on a curve. -/
def model : ConstructibleVerdierCtx 1 where
  Obj := Ob
  suppDim := sd
  suppDim_le_dim := A1
  bounded := A2
  dual := dl
  shift := sh
  suppDim_shift := A3
  suppDim_dual_dual := A4
  suppDim_dual_shift := A5
  cohAt := ca
  suppDim_cohAt := A6
  truncGt := tg
  suppDim_truncGt := A7
  dual_sheaf_vanish_pos := A8
  dual_sheaf_vanish_low := A9
  dual_zero_sheaf := A10
  dual_point_sheaf_nonzero := A11
  trunc_dual_exact_mid := A12
  trunc_dual_exact_right := A13
  IsShortExactSheaf := fun S F Q => S = F ∧ Q = zero ∧ ∀ i : ℤ, i ≠ 0 → sd F i = none
  ses_concentrated := by
    rintro S F Q ⟨rfl, rfl, h⟩
    exact ⟨h, h, fun i _ => rfl⟩
  ses_dual_exact := by
    rintro S F Q ⟨rfl, rfl, _⟩ hF _
    exact hF

theorem ss_ln (j : ℤ) (hj : j ≤ -1) : SatisfiesSupport model (ln j) := by
  intro i
  show suppDimLe (if i = j then some 1 else none) (-i)
  split_ifs with h
  · show ((1 : ℕ) : ℤ) ≤ -i
    omega
  · exact trivial

theorem ss_pt (j : ℤ) (hj : j ≤ 0) : SatisfiesSupport model (pt j) := by
  intro i
  show suppDimLe (if i = j then some 0 else none) (-i)
  split_ifs with h
  · show ((0 : ℕ) : ℤ) ≤ -i
    omega
  · exact trivial

theorem pos {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj) (hM : SatisfiesSupport C M)
    (i : ℤ) (hi : 0 < i) : C.suppDim M i = none := by
  have h := hM i
  cases hs : C.suppDim M i with
  | none => rfl
  | some s =>
    rw [hs] at h
    have h' : (s : ℤ) ≤ -i := h
    omega

theorem key {d : Nat} (C : ConstructibleVerdierCtx d) (n : ℕ) :
    ∀ N : C.Obj, (∀ (j : ℤ) (s : ℕ), C.suppDim N j = some s → (s : ℤ) ≤ -j) →
      (∀ j : ℤ, j < 1 - (n : ℤ) → C.suppDim N j = none) →
      ∀ i : ℤ, i < -(d : ℤ) → C.suppDim (C.dual N) i = none := by
  induction n with
  | zero =>
    intro N hsupp hlow i _
    apply C.dual_zero_sheaf
    intro j
    by_cases hj : j < 1
    · exact hlow j (by omega)
    · cases hs : C.suppDim N j with
      | none => rfl
      | some s =>
        have := hsupp j s hs
        omega
  | succ n ih =>
    intro N hsupp hlow i hi
    obtain ⟨a, ha⟩ : ∃ a : ℤ, a = -(n : ℤ) := ⟨_, rfl⟩
    have hlow' : ∀ j : ℤ, j < a → C.suppDim N j = none := fun j hj => hlow j (by omega)
    have hT : C.suppDim (C.dual (C.truncGt N a)) i = none := by
      apply ih (C.truncGt N a)
      · intro j s hs
        rw [C.suppDim_truncGt] at hs
        split_ifs at hs with h
        exact hsupp j s hs
      · intro j hj
        rw [C.suppDim_truncGt, if_neg (by omega)]
      · exact hi
    have hF : C.suppDim (C.dual (C.shift (C.cohAt N a) (-a))) i = none := by
      rw [C.suppDim_dual_shift]
      have hconc : ∀ k : ℤ, k ≠ 0 → C.suppDim (C.cohAt N a) k = none := by
        intro k hk
        rw [C.suppDim_cohAt, if_neg hk]
      cases hs : C.suppDim N a with
      | none =>
        apply C.dual_zero_sheaf
        intro k
        rw [C.suppDim_cohAt]
        split_ifs
        · exact hs
        · rfl
      | some s =>
        have h0 : C.suppDim (C.cohAt N a) 0 = some s := by
          rw [C.suppDim_cohAt, if_pos rfl, hs]
        have h1 := hsupp a s hs
        have h2 := C.suppDim_le_dim N a s hs
        exact C.dual_sheaf_vanish_low (C.cohAt N a) s hconc h0 (i - -a) (by omega)
    exact C.trunc_dual_exact_mid N a i hlow' hT hF

theorem low {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (hM : SatisfiesSupport C (C.dual M)) (i : ℤ) (hi : i < -(d : ℤ)) : C.suppDim M i = none := by
  obtain ⟨a, b, hab⟩ := C.bounded (C.dual M)
  have h := key C (1 - a).toNat (C.dual M)
    (fun j s hs => by
      have h := hM j
      rw [hs] at h
      exact h)
    (fun j hj => hab j (Or.inl (by omega))) i hi
  rw [C.suppDim_dual_dual] at h
  exact h

end OMA.P_mo_288146

open OMA.S_mo_288146 OMA.P_mo_288146

/-- The support bound kills positive degrees; dualizing, an induction over truncations with the
single-sheaf amplitude bound kills degrees below `-d`; on a curve the truncation triangle gives
`H⁰(D H⁻¹) = 0`, excluding point-supported subsheaves; a three-constructor toy model (zero,
skyscraper, local system in one degree) realizes the examples. -/
theorem OMA.solution : type_of% @OMA.S_mo_288146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d C M hM i hi
    exact pos C M hM i hi
  · intro d C M hM i hi
    exact low C M hM i hi
  · intro C M hP
    obtain ⟨hM, hD⟩ := hP
    have hpos : ∀ i : ℤ, 0 < i → C.suppDim M i = none := pos C M hM
    have hlow : ∀ i : ℤ, i < -1 → C.suppDim M i = none := fun i hi =>
      low C M hD i (by push_cast; omega)
    have h3 : C.suppDim (C.dual (C.cohAt M (-1))) 0 = none := by
      have hTc : ∀ k : ℤ, k ≠ 0 → C.suppDim (C.truncGt M (-1)) k = none := by
        intro k hk
        rw [C.suppDim_truncGt]
        split_ifs with h
        · exact hpos k (by omega)
        · rfl
      have hT := C.dual_sheaf_vanish_pos (C.truncGt M (-1)) hTc (1 + 1) (by norm_num)
      have h1 := C.trunc_dual_exact_right M (-1) 1 (fun j hj => hlow j hj)
        (pos C (C.dual M) hD 1 (by norm_num)) hT
      rw [C.suppDim_dual_shift] at h1
      have e : (1 : ℤ) - -(-1) = 0 := by norm_num
      rw [e] at h1
      exact h1
    refine ⟨?_, ?_, h3, ?_⟩
    · intro i h1 h0
      by_cases hi : 0 < i
      · exact hpos i hi
      · exact hlow i (by omega)
    · have h := hM 0
      rw [neg_zero] at h
      exact h
    · rintro ⟨S, Q, hses, hS0⟩
      obtain ⟨hSc, -, hQc⟩ := C.ses_concentrated S _ Q hses
      have hQ1 := C.dual_sheaf_vanish_pos Q hQc 1 (by norm_num)
      exact C.dual_point_sheaf_nonzero S hSc hS0 (C.ses_dual_exact S _ Q hses h3 hQ1)
  · have e : ca (Ob.pt (-1)) (-1) = Ob.pt 0 := by simp [ca]
    refine ⟨model, Ob.ln (-1), Ob.pt 0, Ob.pt (-1), ⟨ss_ln _ (by norm_num), ss_ln _ (by norm_num)⟩,
      ?_, ?_, ⟨ss_pt _ (by norm_num), ss_pt _ (by norm_num)⟩, ?_, ?_, ss_pt _ (by norm_num), ?_, ?_, ?_⟩
    · show sd (Ob.ln (-1)) (-1) = some 1
      simp [sd]
    · show sd (Ob.ln (-1)) 0 = none
      simp [sd]
    · show sd (Ob.pt 0) 0 = some 0
      simp [sd]
    · show sd (Ob.pt 0) (-1) = none
      simp [sd]
    · intro i h1 h0
      show sd (Ob.pt (-1)) i = none
      simp [sd, h1]
    · refine ⟨ca (Ob.pt (-1)) (-1), Ob.zero, ⟨rfl, rfl, ?_⟩, ?_⟩
      · intro i hi
        show sd (ca (Ob.pt (-1)) (-1)) i = none
        rw [e]
        simp [sd, hi]
      · show sd (ca (Ob.pt (-1)) (-1)) 0 = some 0
        rw [e]
        simp [sd]
    · intro h
      have h1 : suppDimLe (sd (Ob.pt (- -1)) 1) (-1) := h.2 1
      have e2 : sd (Ob.pt (- -1)) 1 = some 0 := by simp [sd]
      rw [e2] at h1
      have h2 : ((0 : ℕ) : ℤ) ≤ -1 := h1
      norm_num at h2
