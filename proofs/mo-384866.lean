import OMAStatements.S_mo_384866
import Mathlib

namespace Pre0Mo384866
open OMA.S_mo_384866

noncomputable def wloop (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))

theorem wloop_sq (t : ℝ) : (wloop t) ^ 2 = loop (1 / 4) t := by
  unfold wloop loop
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem bot_aux (a : ℂ → ℂ) (z : ℂ) (S : Submodule ℂ (H0 a z)) (hS : S = ⊥) (y : H0 a z)
    (hy : y ∈ S) : y = 0 := by
  subst hS
  exact (Submodule.mem_bot ℂ).mp hy

theorem hodge_zero (a : ℂ → ℂ) (z : ℂ) (p : ℕ)
    (T : (hodge a z (p : ℤ)) →ₗ[ℂ] (hodge a z ((p : ℤ) - 1))) : T = 0 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have e : hodge a z (((0 : ℕ) : ℤ) - 1) = ⊥ := by
      unfold hodge
      rw [if_neg (by norm_num)]
    exact bot_aux a z _ e _ (T x).2
  · have e : hodge a z (p : ℤ) = ⊥ := by
      unfold hodge
      rw [if_neg (by omega)]
    apply LinearMap.ext
    intro x
    have hx0 : x = 0 := Subtype.ext (bot_aux a z _ e _ x.2)
    rw [hx0, map_zero, map_zero]

end Pre0Mo384866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384866.main) := by
  intro h
  have hw0 : (Pre0Mo384866.wloop 0) ^ 2 = (fun z : ℂ => z) (((1 / 4 : ℝ)) : ℂ) := by
    rw [Pre0Mo384866.wloop_sq]
    simp [OMA.S_mo_384866.loop]
  have hw1 : (Pre0Mo384866.wloop 1) ^ 2 = (fun z : ℂ => z) (((1 / 4 : ℝ)) : ℂ) := by
    rw [Pre0Mo384866.wloop_sq]
    unfold OMA.S_mo_384866.loop
    have : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  have key := h (fun z => z) differentiableOn_id
    (by
      rintro z ⟨hz, -⟩ w
      have hw : w.val ^ 2 = z := w.2
      intro h0
      have : w.val = 0 := by
        rcases mul_eq_zero.mp h0 with h2 | h2
        · norm_num at h2
        · exact h2
      rw [this] at hw
      exact hz (by rw [← hw]; ring))
    (fun z _ p T => Pre0Mo384866.hodge_zero _ z p T)
    (1 / 4) (by norm_num) (by norm_num) Pre0Mo384866.wloop
    (by unfold Pre0Mo384866.wloop; fun_prop)
    (fun t _ => Pre0Mo384866.wloop_sq t)
    (fun x => x.val) hw0 hw1
  have e0 : Pre0Mo384866.wloop 0 = 1 / 2 := by
    unfold Pre0Mo384866.wloop
    simp
  have e1 : Pre0Mo384866.wloop 1 = -(1 / 2) := by
    unfold Pre0Mo384866.wloop
    rw [Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
    ring
  have key' : Pre0Mo384866.wloop 0 = Pre0Mo384866.wloop 1 := key
  rw [e0, e1] at key'
  norm_num at key'
