import OMAStatements.S_mo_314544
import Mathlib

namespace OMA.S_mo_314544.Aux
open OMA.S_mo_314544

variable {K : Type} [Field K]

theorem u3_ext {g h : U3 K} (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) : g = h := by
  cases g; cases h; simp_all

theorem heis_ext {a b : Heis3 K} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem mul_x (g h : U3 K) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : U3 K) : (g * h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : U3 K) : (g * h).z = g.z + h.z + g.x * h.y := rfl
@[simp] theorem inv_x (g : U3 K) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_y (g : U3 K) : g⁻¹.y = -g.y := rfl
@[simp] theorem inv_z (g : U3 K) : g⁻¹.z = -g.z + g.x * g.y := rfl
@[simp] theorem one_x : (1 : U3 K).x = 0 := rfl
@[simp] theorem one_y : (1 : U3 K).y = 0 := rfl
@[simp] theorem one_z : (1 : U3 K).z = 0 := rfl

theorem log_exp (a : Heis3 K) : logU3 (expU3 a) = a :=
  heis_ext rfl rfl (by simp [logU3, expU3])

theorem exp_log (g : U3 K) : expU3 (logU3 g) = g :=
  u3_ext rfl rfl (by simp [logU3, expU3])

theorem bch (h2 : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 a * expU3 b = expU3 (heisAdd (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b))) := by
  apply u3_ext <;> simp [expU3, heisAdd, heisSmul, heisBr]
  field_simp; ring

theorem comm_exp (a b : Heis3 K) :
    expU3 a * expU3 b * (expU3 a)⁻¹ * (expU3 b)⁻¹ = expU3 (heisBr a b) := by
  apply u3_ext <;> simp [expU3, heisBr] <;> ring

theorem exp_add (h2 : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 (heisAdd a b) = expU3 a * expU3 b * expU3 (heisSmul (-(2 : K)⁻¹) (heisBr a b)) := by
  apply u3_ext <;> simp [expU3, heisAdd, heisSmul, heisBr]
  field_simp; ring

theorem exp_smul (a : Heis3 K) (c : K) : expU3 (heisSmul c a) = malcevPow (expU3 a) c := by
  rw [malcevPow, log_exp]

theorem psi_smul (φ : U3 K → U3 K)
    (hpow : ∀ (g : U3 K) (c : K), φ (malcevPow g c) = malcevPow (φ g) c) (c : K) (a : Heis3 K) :
    logU3 (φ (expU3 (heisSmul c a))) = heisSmul c (logU3 (φ (expU3 a))) := by
  rw [exp_smul, hpow, malcevPow, log_exp]

end OMA.S_mo_314544.Aux

open OMA.S_mo_314544 OMA.S_mo_314544.Aux in
/-- Explicit coordinate computations in U3: exp/log are inverse, BCH and the commutator formula
hold exactly; Malcev morphisms correspond to Lie homs via BCH (using that exp(a+b) =
exp a exp b exp(-[a,b]/2)); Galois conjugation breaks the √2-power; the shift moves the support. -/
theorem OMA.solution : type_of% @OMA.S_mo_314544.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2
    refine ⟨log_exp, exp_log, bch h2, comm_exp, fun g => ⟨?_, ?_⟩, fun g c d => ⟨?_, ?_⟩⟩
    · apply u3_ext <;> simp [malcevPow, expU3, logU3, heisSmul]
    · rw [malcevPow]
      apply u3_ext <;> simp [expU3, logU3, heisSmul]
    · apply u3_ext
      · simp [malcevPow, expU3, logU3, heisSmul] <;> ring
      · simp [malcevPow, expU3, logU3, heisSmul] <;> ring
      · simp [malcevPow, expU3, logU3, heisSmul]
        have ht : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
        generalize (2 : K)⁻¹ = s at ht ⊢
        linear_combination (c * d * g.x * g.y) * ht
    · rw [malcevPow, malcevPow, malcevPow, log_exp]
      apply u3_ext <;> simp [expU3, heisSmul] <;> ring
  · intro K _ h2 φ
    have key_fwd : IsMalcevHom φ → IsLieHom (fun a => logU3 (φ (expU3 a))) := by
      rintro ⟨hmul, hpow⟩
      let F : U3 K →* U3 K := MonoidHom.mk' φ hmul
      have hinv : ∀ g, φ g⁻¹ = (φ g)⁻¹ := fun g => map_inv F g
      have hφexp : ∀ a, φ (expU3 a) = expU3 (logU3 (φ (expU3 a))) := fun a => (exp_log _).symm
      have hsm := psi_smul φ hpow
      have hbr : ∀ a b, logU3 (φ (expU3 (heisBr a b))) =
          heisBr (logU3 (φ (expU3 a))) (logU3 (φ (expU3 b))) := by
        intro a b
        rw [← comm_exp, hmul, hmul, hmul, hinv, hinv, hφexp a, hφexp b, comm_exp, log_exp, log_exp, log_exp]
      refine ⟨fun a b => ?_, hsm, hbr⟩
      beta_reduce
      obtain ⟨A, hA'⟩ : ∃ A, logU3 (φ (expU3 a)) = A := ⟨_, rfl⟩
      obtain ⟨B, hB'⟩ : ∃ B, logU3 (φ (expU3 b)) = B := ⟨_, rfl⟩
      have hφa : φ (expU3 a) = expU3 A := by rw [← hA', exp_log]
      have hφb : φ (expU3 b) = expU3 B := by rw [← hB', exp_log]
      rw [exp_add h2, hmul, hmul, hφexp (heisSmul _ _), hsm, hbr, hA', hB', hφa, hφb,
        ← exp_add h2, log_exp]
    refine ⟨⟨key_fwd, ?_⟩, ?_⟩
    · rintro ⟨hadd, hsm, hbr⟩
      beta_reduce at hadd hsm hbr
      have hφ : ∀ g, φ g = expU3 (logU3 (φ (expU3 (logU3 g)))) := by
        intro g; rw [exp_log, exp_log]
      refine ⟨fun g h => ?_, fun g c => ?_⟩
      · rw [hφ (g * h), hφ g, hφ h, bch h2]
        conv_lhs => rw [← exp_log g, ← exp_log h, bch h2, log_exp]
        simp only [hadd, hsm, hbr]
      · rw [hφ (malcevPow g c)]
        simp only [malcevPow, log_exp, hsm, exp_log]
    · rintro ⟨hmul, -⟩ g ⟨hx, hy⟩
      let F : U3 K →* U3 K := MonoidHom.mk' φ hmul
      have hg : g = expU3 ⟨1, 0, 0⟩ * expU3 ⟨0, g.z, 0⟩ * (expU3 ⟨1, 0, 0⟩)⁻¹ *
          (expU3 ⟨0, g.z, 0⟩)⁻¹ := by
        apply u3_ext <;> simp [expU3, hx, hy]
      rw [hg]
      change InAugFil2 (F _)
      simp only [map_mul, map_inv]
      constructor <;> simp
  · have qadd : ∀ u v : QSqrt2, u + v = ⟨u.re + v.re, u.im + v.im⟩ := fun _ _ => rfl
    have qmul : ∀ u v : QSqrt2,
        u * v = ⟨u.re * v.re + 2 * u.im * v.im, u.re * v.im + u.im * v.re⟩ := fun _ _ => rfl
    have cadd : ∀ u v : QSqrt2, conjQSqrt2 (u + v) = conjQSqrt2 u + conjQSqrt2 v := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [qadd, conjQSqrt2, QSqrt2.mk.injEq]; first | trivial | (constructor <;> first | trivial | ring)
    have cmul : ∀ u v : QSqrt2, conjQSqrt2 (u * v) = conjQSqrt2 u * conjQSqrt2 v := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [qmul, conjQSqrt2, QSqrt2.mk.injEq]; first | trivial | (constructor <;> first | trivial | ring)
    have cc : ∀ u : QSqrt2, conjQSqrt2 (conjQSqrt2 u) = u := by
      rintro ⟨a, b⟩; simp [conjQSqrt2]
    refine ⟨fun g h => ?_, fun g => ?_, fun g ⟨hx, hy⟩ => ?_, ?_⟩
    · apply u3_ext <;> simp [conjU3, cadd, cmul]
    · apply u3_ext <;> simp [conjU3, cc]
    · refine ⟨?_, ?_⟩ <;> simp only [conjU3] <;> simp [hx, hy, conjQSqrt2] <;> rfl
    · rintro ⟨-, hpow⟩
      have := congrArg (fun g : U3 QSqrt2 => g.x.im)
        (hpow ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ ⟨0, 1⟩)
      simp only [malcevPow, expU3, logU3, heisSmul, conjU3, conjQSqrt2, qmul] at this
      norm_num at this
  · intro K _
    refine ⟨fun f g => rfl, fun c f => rfl, ⟨fun n => if n = 1 then 1 else 0, ?_, ?_⟩⟩
    · intro n hn; have : n = 0 := by omega
      subst this; simp
    · intro h
      have := h 0 (by norm_num)
      simp [shiftLeft] at this
