import OMAStatements.S_mo_23347
import Mathlib

namespace OMA.P_mo_23347
open OMA.S_mo_23347 FreeAbelianGroup

variable {X : Type*}

theorem step_family {T : X → X → X → Prop} {p q : FreeAbelianGroup X} (h : Step T p q) :
    Family p := by
  induction h with
  | keep hu => exact hu
  | split _ => exact Family.single _
  | sum _ _ h1 h2 => exact Family.sum h1 h2

theorem step_rel {T : X → X → X → Prop} {p q : FreeAbelianGroup X} (h : Step T p q) :
    p - q ∈ relations T := by
  induction h with
  | keep _ => simp
  | @split a b c hT => exact AddSubgroup.subset_closure ⟨a, b, c, hT, rfl⟩
  | @sum a b c d _ _ h1 h2 =>
    have := AddSubgroup.add_mem _ h1 h2
    have e : a + c - (b + d) = (a - b) + (c - d) := by abel
    rw [e]; exact this

theorem family_nsmul {x : FreeAbelianGroup X} (hx : Family x) (n : ℕ) : Family (n • x) := by
  induction n with
  | zero => simpa using (Family.empty : Family (0 : FreeAbelianGroup X))
  | succ n ih => rw [succ_nsmul]; exact Family.sum ih hx

theorem rel_decomp {T : X → X → X → Prop} {v : FreeAbelianGroup X} (hv : v ∈ relations T) :
    ∃ p q r s, Step T p q ∧ Step T r s ∧ v = (p - q) - (r - s) := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨a, b, c, hT, rfl⟩ := hv
    exact ⟨of b, of a + of c, 0, 0, Step.split hT, Step.keep Family.empty, by simp⟩
  | zero => exact ⟨0, 0, 0, 0, Step.keep Family.empty, Step.keep Family.empty, by simp⟩
  | add v w _ _ ihv ihw =>
    obtain ⟨p, q, r, s, h1, h2, rfl⟩ := ihv
    obtain ⟨p', q', r', s', h1', h2', rfl⟩ := ihw
    exact ⟨p + p', q + q', r + r', s + s', Step.sum h1 h1', Step.sum h2 h2', by abel⟩
  | neg v _ ihv =>
    obtain ⟨p, q, r, s, h1, h2, rfl⟩ := ihv
    exact ⟨r, s, p, q, h2, h1, by abel⟩

end OMA.P_mo_23347

open OMA.S_mo_23347 OMA.P_mo_23347 in
/-- n(x-y) in the relation subgroup decomposes as (p-q)-(r-s) with p→q, r→s splitting steps; add u = p+r to both sides. Conversely every step differs by a relation. -/
theorem OMA.solution : type_of% @OMA.S_mo_23347.main := by
  intro X T x y hx hy
  have key : ∀ n : ℕ, n • (QuotientAddGroup.mk' (relations T)) (x - y) = 0 ↔
      n • (x - y) ∈ relations T := by
    intro n
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [key] at h
    obtain ⟨p, q, r, s, h1, h2, he⟩ := rel_decomp h
    refine ⟨n, hn, p + r, n • x + q + r, Family.sum (step_family h1) (step_family h2), ?_, ?_⟩
    · have := Step.sum (Step.keep (family_nsmul hx n)) (Step.sum h1 (Step.keep (step_family h2)))
      rw [← add_assoc (n • x) q r] at this
      exact this
    · have := Step.sum (Step.keep (family_nsmul hy n)) (Step.sum (Step.keep (step_family h1)) h2)
      have e : n • y + (p + s) = n • x + q + r := by
        calc n • y + (p + s) = (n • x - n • y - ((p - q) - (r - s))) + (n • y + (p + s)) := by
                rw [← smul_sub, he, sub_self, zero_add]
          _ = n • x + q + r := by abel
      rw [e] at this
      exact this
  · rintro ⟨n, hn, u, z, _, h1, h2⟩
    refine ⟨n, hn, ?_⟩
    rw [key]
    have := AddSubgroup.sub_mem _ (step_rel h1) (step_rel h2)
    have e : n • x + u - z - (n • y + u - z) = n • (x - y) := by rw [smul_sub]; abel
    rw [e] at this
    exact this
