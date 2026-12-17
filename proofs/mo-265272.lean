import OMAStatements.S_mo_265272
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OMA.P_mo_265272
open OMA.S_mo_265272

theorem m_pos (u : ℝ) : 0 < m u := by unfold m; positivity

theorem hm (u : ℝ) : HasDerivAt (fun r => m r) (m u) u := by
  unfold m; exact (Real.hasDerivAt_exp u).const_mul 4

theorem dL_du (d : Data) (e u p q z : ℝ) :
    deriv (fun r => L d e r p q z) u =
      -2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u +
      z * (2 * (d.ax + d.by' - m u * d.Hx) * (-(m u * d.Hx)) +
        2 * (d.bx - d.ay - m u * d.Hy) * (-(m u * d.Hy))) := by
  have hne : m u ≠ 0 := (m_pos u).ne'
  have h := (((hasDerivAt_const u ((p ^ 2 + q ^ 2) / 2)).sub
    ((((hm u).const_mul 2).mul_const (d.H ^ 2)).add
      (HasDerivAt.div (hasDerivAt_const u (e * 2 * (d.a ^ 2 + d.b ^ 2))) (hm u) hne))).add
    (((HasDerivAt.pow ((hasDerivAt_const u (d.ax + d.by')).sub ((hm u).mul_const d.Hx)) 2).add
      (HasDerivAt.pow ((hasDerivAt_const u (d.bx - d.ay)).sub ((hm u).mul_const d.Hy)) 2)).const_mul z))
  have h2 : HasDerivAt (fun r => L d e r p q z) _ u := h
  rw [h2.deriv]
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem dL_dp (d : Data) (e u p q z : ℝ) : px d e u p q z = p := by
  unfold px
  have h := ((((hasDerivAt_pow 2 p).add_const (q ^ 2)).div_const 2).sub_const
    (2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u)).add_const
    (z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2))
  rw [show (fun r => L d e u r q z) = fun r => (r ^ 2 + q ^ 2) / 2 -
      (2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u) +
      z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2) from rfl]
  rw [h.deriv]; norm_num

theorem dL_dq (d : Data) (e u p q z : ℝ) : py d e u p q z = q := by
  unfold py
  have h := ((((hasDerivAt_pow 2 q).const_add (p ^ 2)).div_const 2).sub_const
    (2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u)).add_const
    (z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2))
  rw [show (fun r => L d e u p r z) = fun r => (p ^ 2 + r ^ 2) / 2 -
      (2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u) +
      z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2) from rfl]
  rw [h.deriv]; norm_num

theorem dL_dz (d : Data) (e u p q z : ℝ) :
    deriv (L d e u p q) z =
      (d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2 := by
  have h := (hasDerivAt_mul_const
    ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2) (x := z)).const_add
    ((p ^ 2 + q ^ 2) / 2 - (2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u))
  have e1 : L d e u p q = fun z => (p ^ 2 + q ^ 2) / 2 -
      (2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u) +
      z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2) := by
    funext z; unfold L; ring
  rw [e1, h.deriv]

theorem extra_zero (d : Data) (u z : ℝ) (h : codazzi d u ∨ z = 0) :
    z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2) = 0 := by
  rcases h with ⟨h1, h2⟩ | h
  · rw [h1, h2]; ring
  · rw [h]; ring

end OMA.P_mo_265272

open OMA.S_mo_265272 OMA.P_mo_265272 in
/-- Explicit derivative computations with HasDerivAt, then field_simp/ring identities; the stress identity is the Lagrange identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_265272.main := by
  intro d u p q z lap
  have hmp := m_pos u
  have hne : m u ≠ 0 := hmp.ne'
  refine ⟨fun e => ⟨dL_dp d e u p q z, dL_dq d e u p q z⟩, ?_, ?_, ?_⟩
  · rw [dL_du, dL_dz]
    constructor
    · rintro ⟨h1, h2⟩
      have hR1 : d.ax + d.by' - m u * d.Hx = 0 := by nlinarith [sq_nonneg (d.ax + d.by' - m u * d.Hx), sq_nonneg (d.bx - d.ay - m u * d.Hy)]
      have hR2 : d.bx - d.ay - m u * d.Hy = 0 := by nlinarith [sq_nonneg (d.ax + d.by' - m u * d.Hx), sq_nonneg (d.bx - d.ay - m u * d.Hy)]
      rw [hR1, hR2] at h1
      refine ⟨?_, by linarith, by linarith⟩
      unfold detS
      rw [← h1]
      field_simp
      ring
    · rintro ⟨h1, h2, h3⟩
      have hR1 : d.ax + d.by' - m u * d.Hx = 0 := by linarith
      have hR2 : d.bx - d.ay - m u * d.Hy = 0 := by linarith
      rw [hR1, hR2]
      refine ⟨?_, by ring⟩
      unfold detS at h1
      field_simp at h1
      field_simp
      linarith
  · intro hc
    have hz := extra_zero d u z hc
    have hL1 : L d 1 u p q z = m u * (2 * spinSq u p q - shapeSq d u) := by
      unfold L; rw [hz]; unfold spinSq shapeSq; field_simp; ring
    have hL2 : L d (-1) u p q z = m u * (2 * spinSq u p q - 2 * detS d u) := by
      unfold L; rw [hz]; unfold spinSq detS; field_simp; ring
    refine ⟨⟨hL1, ?_⟩, ⟨hL2, ?_⟩⟩
    · intro X Y
      unfold stress; rw [dL_dp, dL_dq, hL1]; unfold spinSq; field_simp; ring
    · intro X Y
      unfold stress; rw [dL_dp, dL_dq, hL2]; unfold spinSq; field_simp; ring
  · intro A2 hH hab e
    rw [dL_du, hH]
    have hab' : d.a ^ 2 + d.b ^ 2 = 4 * A2 := hab
    rw [hab', Real.exp_neg]
    unfold m
    have hexp := Real.exp_pos u
    constructor
    · intro h
      rw [← h]; field_simp; ring
    · intro h
      field_simp at h ⊢
      linarith
