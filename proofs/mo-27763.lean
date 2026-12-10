import OMAStatements.S_mo_27763
import Mathlib

namespace Pre0Mo27763
open OMA.S_mo_27763

theorem dispatch_eq (k : ℕ) : ∀ b : Bool, dispatch k b =
    (k / 2 + (if b then 0 else k % 2), k / 2 + (if b then k % 2 else 0),
      if k % 2 = 0 then b else !b) := by
  induction k with
  | zero => intro b; cases b <;> rfl
  | succ k ih =>
    intro b
    have h := ih (!b)
    show (let (l, r, e) := dispatch k (!b);
      (l + (if b then 0 else 1), r + (if b then 1 else 0), e)) = _
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h1 : (k + 1) % 2 = 1 := by omega
      have h2 : (k + 1) / 2 = k / 2 := by omega
      cases b <;> simp [hk, h1, h2]
    · have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
      cases b <;> simp [hk, h1, h2]

end Pre0Mo27763

theorem OMA.solution : type_of% @OMA.S_mo_27763.main := by
  intro fresh coin c d t
  induction t with
  | zero => rfl
  | succ t ih =>
    show (let (p, q) := OMA.S_mo_27763.routed fresh coin c d t
           let out := fun n => OMA.S_mo_27763.dispatch (p n) (if fresh then coin t n else q n)
           ((fun n => (out (n-1)).2.1 + (out (n+1)).1), fun n => (out n).2.2)) =
      (let (p, q) := OMA.S_mo_27763.split fresh coin c d t
           let b := fun n => if fresh then coin t n else q n
           ((fun n => (p (n-1)/2 + (if b (n-1) then p (n-1)%2 else 0)) + (p (n+1)/2 + (if b (n+1) then 0 else p (n+1)%2))), fun n => if p n % 2 = 0 then b n else !(b n)))
    rw [ih]
    simp only [Pre0Mo27763.dispatch_eq]
