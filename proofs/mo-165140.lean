import OMAStatements.S_mo_165140
import Mathlib
namespace OMA.P_mo_165140
open OMA.S_mo_165140
theorem lp {V : Type} (D : Data V) (c : Loop V) :
    localProduct D c = sign (xor (parity (opposing D) c) (parity (leaves D) c)) := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    simp only [localProduct, parity, ih]
    cases opposing D a <;> cases leaves D a <;>
      cases parity (opposing D) t <;> cases parity (leaves D) t <;> simp [sign]
end OMA.P_mo_165140
/-- localProduct is the sign of the parity bit; the handle factor 1 - x - y - xy equals 2·sign(q a ∧ q b) by four cases, then induct. -/
theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  intro V D cycles
  induction cycles with
  | nil => simp [OMA.S_mo_165140.stateSum, OMA.S_mo_165140.arf, OMA.S_mo_165140.sign]
  | cons h t ih =>
    obtain ⟨a, b⟩ := h
    simp only [OMA.S_mo_165140.stateSum, OMA.S_mo_165140.arf, ih, OMA.P_mo_165140.lp,
      OMA.S_mo_165140.q, List.length_cons, pow_succ]
    cases OMA.S_mo_165140.parity (OMA.S_mo_165140.opposing D) a <;>
    cases OMA.S_mo_165140.parity (OMA.S_mo_165140.leaves D) a <;>
    cases OMA.S_mo_165140.parity (OMA.S_mo_165140.opposing D) b <;>
    cases OMA.S_mo_165140.parity (OMA.S_mo_165140.leaves D) b <;>
    cases OMA.S_mo_165140.arf D t <;> simp [OMA.S_mo_165140.sign] <;> ring
