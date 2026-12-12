import OMAStatements.S_mo_161453

namespace OMA.S_mo_161453.Aux
open OMA.S_mo_161453

lemma detG_eq (y : V) (u v : ℝ) : detG y u v = u * radial y u v := by
  simp only [detG, radial, energy, dot]; ring

lemma GH (y : V) (u v : ℝ) (h : detG y u v ≠ 0) (a : V) : G y u v (H y u v a) = a := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨a1, a2⟩ := a
  simp only [G, H, dot]
  ext
  · field_simp
    simp only [detG, dot]
    ring
  · field_simp
    simp only [detG, dot]
    ring

lemma HG (y : V) (u v : ℝ) (h : detG y u v ≠ 0) (a : V) : H y u v (G y u v a) = a := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨a1, a2⟩ := a
  simp only [G, H, dot]
  ext
  · field_simp
    simp only [detG, dot]
    ring
  · field_simp
    simp only [detG, dot]
    ring

lemma sq_pos_of_ne (x : V) (hx : x ≠ 0) : 0 < x.1 ^ 2 + x.2 ^ 2 := by
  by_contra hc
  apply hx
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact Prod.ext h1 h2

lemma dotG_pos (y : V) (u v : ℝ) (hu : 0 < u) (hR : 0 < radial y u v) (x : V) (hx : x ≠ 0) :
    0 < dot (G y u v x) x := by
  have hx2 := sq_pos_of_ne x hx
  have hR' : 0 < u + (y.1 ^ 2 + y.2 ^ 2) * v := by
    have : radial y u v = u + (y.1 ^ 2 + y.2 ^ 2) * v := by
      simp only [radial, energy, dot]; ring
    linarith
  have e : dot (G y u v x) x = u * (x.1 ^ 2 + x.2 ^ 2) + v * (y.1 * x.1 + y.2 * x.2) ^ 2 := by
    simp only [G, dot]; ring
  rw [e]
  have cs : (y.1 * x.1 + y.2 * x.2) ^ 2 ≤ (y.1 ^ 2 + y.2 ^ 2) * (x.1 ^ 2 + x.2 ^ 2) := by
    nlinarith [sq_nonneg (y.1 * x.2 - y.2 * x.1)]
  rcases le_or_gt 0 v with hv | hv
  · nlinarith [mul_pos hu hx2, mul_nonneg hv (sq_nonneg (y.1 * x.1 + y.2 * x.2))]
  · nlinarith [mul_le_mul_of_nonpos_left cs hv.le, mul_pos hR' hx2]

lemma dotH_pos (y : V) (u v : ℝ) (hu : 0 < u) (hR : 0 < radial y u v) (x : V) (hx : x ≠ 0) :
    0 < dot (H y u v x) x := by
  have hx2 := sq_pos_of_ne x hx
  have hR' : 0 < u + (y.1 ^ 2 + y.2 ^ 2) * v := by
    have : radial y u v = u + (y.1 ^ 2 + y.2 ^ 2) * v := by
      simp only [radial, energy, dot]; ring
    linarith
  have hD : 0 < detG y u v := by rw [detG_eq]; exact mul_pos hu hR
  have e : dot (H y u v x) x =
      (u * (x.1 ^ 2 + x.2 ^ 2) + v * (y.2 * x.1 - y.1 * x.2) ^ 2) / detG y u v := by
    simp only [H, dot]; field_simp; ring
  rw [e]
  apply div_pos _ hD
  have cs : (y.2 * x.1 - y.1 * x.2) ^ 2 ≤ (y.1 ^ 2 + y.2 ^ 2) * (x.1 ^ 2 + x.2 ^ 2) := by
    nlinarith [sq_nonneg (y.1 * x.1 + y.2 * x.2)]
  rcases le_or_gt 0 v with hv | hv
  · nlinarith [mul_pos hu hx2, mul_nonneg hv (sq_nonneg (y.2 * x.1 - y.1 * x.2))]
  · nlinarith [mul_le_mul_of_nonpos_left cs hv.le, mul_pos hR' hx2]

lemma dotG_nonneg (y : V) (u v : ℝ) (hu : 0 < u) (hR : 0 < radial y u v) (x : V) :
    0 ≤ dot (G y u v x) x := by
  by_cases hx : x = 0
  · subst hx; simp [G, dot]
  · exact (dotG_pos y u v hu hR x hx).le

lemma dotH_nonneg (y : V) (u v : ℝ) (hu : 0 < u) (hR : 0 < radial y u v) (x : V) :
    0 ≤ dot (H y u v x) x := by
  by_cases hx : x = 0
  · subst hx; simp [H, dot]
  · exact (dotH_pos y u v hu hR x hx).le

lemma hasDerivAt_lin (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a

lemma hasDerivAt_energy (y c : V) :
    HasDerivAt (fun s : ℝ => energy (y + s • c)) (dot y c) 0 := by
  have := (((hasDerivAt_lin y.1 c.1).mul (hasDerivAt_lin y.1 c.1)).add
    ((hasDerivAt_lin y.2 c.2).mul (hasDerivAt_lin y.2 c.2))).div_const 2
  refine (this.congr_deriv (by simp [dot]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [energy, dot, Pi.add_apply, Pi.mul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]

lemma hasDerivAt_dot (y c a : V) :
    HasDerivAt (fun s : ℝ => dot (y + s • c) a) (dot c a) 0 := by
  have := ((hasDerivAt_lin y.1 c.1).mul_const a.1).add ((hasDerivAt_lin y.2 c.2).mul_const a.2)
  refine (this.congr_deriv (by simp [dot])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp [dot]

lemma hasDerivAt_comp_energy (f : ℝ → ℝ) (d : ℝ) (y c : V) (hf : HasDerivAt f d (energy y)) :
    HasDerivAt (fun s : ℝ => f (energy (y + s • c))) (d * dot y c) 0 :=
  hf.comp_of_eq 0 (hasDerivAt_energy y c) (by simp)

lemma hasDerivAt_column (f g : ℝ → ℝ) (d e : ℝ) (y : V) (hf : HasDerivAt f d (energy y))
    (hg : HasDerivAt g e (energy y)) (a c : V) :
    HasDerivAt (fun s : ℝ => column f g a (y + s • c))
      (d * dot y c * a.1 + (e * dot y c * dot y a * y.1 + g (energy y) * dot c a * y.1 +
          g (energy y) * dot y a * c.1),
       d * dot y c * a.2 + (e * dot y c * dot y a * y.2 + g (energy y) * dot c a * y.2 +
          g (energy y) * dot y a * c.2)) 0 := by
  have hF := hasDerivAt_comp_energy f d y c hf
  have hG := hasDerivAt_comp_energy g e y c hg
  have hD := hasDerivAt_dot y c a
  have h1 := ((hF.mul_const a.1).add ((hG.mul hD).mul (hasDerivAt_lin y.1 c.1)))
  have h2 := ((hF.mul_const a.2).add ((hG.mul hD).mul (hasDerivAt_lin y.2 c.2)))
  refine ((h1.prodMk h2).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  · simp
    constructor <;> ring
  · simp [column, G, dot]

lemma along_column (f g : ℝ → ℝ) (d e : ℝ) (y : V) (hf : HasDerivAt f d (energy y))
    (hg : HasDerivAt g e (energy y)) (a c : V) :
    along (column f g a) y c =
      (d * dot y c * a.1 + (e * dot y c * dot y a * y.1 + g (energy y) * dot c a * y.1 +
          g (energy y) * dot y a * c.1),
       d * dot y c * a.2 + (e * dot y c * dot y a * y.2 + g (energy y) * dot c a * y.2 +
          g (energy y) * dot y a * c.2)) :=
  (hasDerivAt_column f g d e y hf hg a c).deriv

end OMA.S_mo_161453.Aux

open OMA.S_mo_161453 OMA.S_mo_161453.Aux in
/-- Explicit coordinate algebra: G and H are mutually inverse, positivity by Cauchy–Schwarz,
and the bracket equals (d·R − g·f)·(−y₂, y₁). -/
theorem OMA.solution : type_of% @OMA.S_mo_161453.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y u v hu hR
    have hD : 0 < detG y u v := by rw [detG_eq]; exact mul_pos hu hR
    refine ⟨hD, fun a => ⟨GH y u v hD.ne' a, HG y u v hD.ne' a⟩, ?_, ?_⟩
    · intro a ha
      have : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
        by_contra hc
        exact ha (Prod.ext (not_not.1 (not_or.1 hc).1) (not_not.1 (not_or.1 hc).2))
      simp only [metric]
      rcases this with h | h
      · linarith [dotG_pos y u v hu hR _ h, dotH_nonneg y u v hu hR a.2]
      · linarith [dotG_nonneg y u v hu hR a.1, dotH_pos y u v hu hR _ h]
    · intro a b
      have hD' := hD.ne'
      obtain ⟨y1, y2⟩ := y
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
      obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := b
      simp only [metric, J, G, H, dot, Prod.neg_mk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · field_simp; ring
      · ext <;> simp only <;> field_simp <;> simp only [detG, dot] <;> ring
      · field_simp; simp only [detG, dot]; ring
      · field_simp; simp only [detG, dot]; ring
  · intro f g y d e hf hg hfpos
    have hb : bracket f g y =
        (-((d * (f (energy y) + (y.1^2+y.2^2) * g (energy y)) - g (energy y) * f (energy y)) * y.2),
          (d * (f (energy y) + (y.1^2+y.2^2) * g (energy y)) - g (energy y) * f (energy y)) * y.1) := by
      simp only [bracket]
      rw [along_column f g d e y hf hg, along_column f g d e y hf hg]
      simp only [column, G, dot]
      ext <;> simp <;> ring
    have h2E : 2 * energy y = y.1^2 + y.2^2 := by simp only [energy, dot]; ring
    rw [← h2E] at hb
    generalize energy y = E at hb h2E hfpos ⊢
    generalize f E = F at hb hfpos ⊢
    generalize g E = G0 at hb ⊢
    rw [hb, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, prescription]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hK : d * (F + 2 * E * G0) - G0 * F = 0
      · right
        have ht : 2 * E * d - F ≠ 0 := by
          intro ht
          have : d * F = 0 := by linear_combination hK - G0 * ht
          rcases mul_eq_zero.1 this with h | h
          · rw [h] at ht; linarith
          · linarith
        refine ⟨ht, ?_⟩
        rw [eq_div_iff ht]
        linear_combination hK
      · left
        have hy2 : y.2 = 0 := by
          rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
          · exact absurd h hK
          · exact h
        have hy1 : y.1 = 0 := by
          rcases mul_eq_zero.1 h2 with h | h
          · exact absurd h hK
          · exact h
        exact Prod.ext hy1 hy2
    · rintro (rfl | ⟨ht, hg'⟩)
      · simp
      · have hK : d * (F + 2 * E * G0) - G0 * F = 0 := by
          rw [eq_div_iff ht] at hg'; linear_combination hg'
        simp [hK]
  · intro f y d v hf hfpos ht hv
    have hR : radial y (f (energy y)) v = -(f (energy y))^2 / (2 * energy y * d - f (energy y)) := by
      simp only [radial]; rw [hv, prescription]; field_simp; ring
    have hdet : detG y (f (energy y)) v ≠ 0 := by
      rw [detG_eq, hR]
      exact mul_ne_zero hfpos.ne' (div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hfpos.ne')) ht)
    have hdetv : detG y (f (energy y)) v = -(f (energy y))^3 / (2 * energy y * d - f (energy y)) := by
      rw [detG_eq, hR]; field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR]
      rcases lt_or_gt_of_ne ht with h | h
      · constructor
        · intro _; linarith
        · intro _; exact div_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) h
      · constructor
        · intro h'
          exact absurd h' (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.2 (by positivity)) h.le))
        · intro h'; linarith
    · intro a
      have hF := hasDerivAt_comp_energy f d y a hf
      have hne : f (energy (y + (0:ℝ) • a)) ≠ 0 := by simpa using hfpos.ne'
      have h1 := (hasDerivAt_lin y.1 a.1).div hF hne
      have h2 := (hasDerivAt_lin y.2 a.2).div hF hne
      refine ((h1.prodMk h2).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)
      · simp only [zero_smul, add_zero, zero_mul, H]
        rw [hdetv, hv, prescription]
        generalize f (energy y) = F at *
        generalize hT : 2 * energy y * d - F = T at *
        have hFne : F ≠ 0 := hfpos.ne'
        ext <;> simp only <;> field_simp <;> rw [← hT] <;> simp only [energy, dot] <;> ring
      · simp only [imag, Pi.div_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
    · refine Function.bijective_iff_has_inverse.2 ⟨fun b => (b.1, G y (f (energy y)) v b.2), ?_, ?_⟩
      · intro a; simp only [tangent]; rw [GH _ _ _ hdet]
      · intro b; simp only [tangent]; rw [HG _ _ _ hdet]
    · intro a
      simp only [tangent, J, standard]
      rw [HG _ _ _ hdet]
  · intro y
    have h2E : 2 * energy y = y.1^2 + y.2^2 := by simp only [energy, dot]; ring
    refine ⟨by simpa using (hasDerivAt_id (energy y)).const_mul 2, h2E,
      by rintro rfl; simp [energy, dot], fun hy => ?_⟩
    have hp := sq_pos_of_ne y hy
    have hne : 2 * energy y * 2 - 2 * energy y ≠ 0 := by intro h; nlinarith
    have hE0 : energy y ≠ 0 := by intro h; rw [h] at h2E; linarith
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [prescription]; field_simp; ring
    · simp only [radial]; nlinarith
    · simp only [radial]; ring
  · intro y
    refine ⟨hasDerivAt_const _ _, by simp [prescription], by simp [radial], ?_, ?_⟩
    · funext a; simp [J, standard, H, G, detG]
    · intro a b; simp [metric, G, H, detG, dot]
