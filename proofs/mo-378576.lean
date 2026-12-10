import OMAStatements.S_mo_378576
import Mathlib

namespace Pre0Mo378576

theorem proper : IsProperMap (fun q : ℝ × (ℝ × ℝ) => (OMA.S_mo_378576.translate q.1 q.2, q.2)) := by
  have hl : Function.LeftInverse
      (fun r : (ℝ × ℝ) × (ℝ × ℝ) => ((r.1.1 - r.2.1, r.2) : ℝ × (ℝ × ℝ)))
      (fun q : ℝ × (ℝ × ℝ) => (OMA.S_mo_378576.translate q.1 q.2, q.2)) := by
    rintro ⟨t, x, y⟩
    simp [OMA.S_mo_378576.translate]
  have hf : Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) => ((r.1.1 - r.2.1, r.2) : ℝ × (ℝ × ℝ))) := by
    fun_prop
  have hg : Continuous (fun q : ℝ × (ℝ × ℝ) => (OMA.S_mo_378576.translate q.1 q.2, q.2)) := by
    unfold OMA.S_mo_378576.translate
    fun_prop
  exact (hl.isClosedEmbedding hf hg).isProperMap

end Pre0Mo378576

theorem OMA.solution : type_of% @OMA.S_mo_378576.main := by
  refine ⟨Pre0Mo378576.proper, fun p => 1 / (1 + p.1 ^ 2), ?_, ?_, ?_⟩
  · have : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 ≠ 0 := fun p => by positivity
    fun_prop (disch := exact this _)
  · intro p
    positivity
  · rintro ⟨f, -, hinv, hM, hb⟩
    have hzero : ∀ p : ℝ × ℝ, f p = 0 := by
      intro p
      by_contra hne
      have hc : 0 < |f p| := abs_pos.mpr hne
      have h1 := hinv (1 / |f p| - p.1) p
      have h2 := hb (OMA.S_mo_378576.translate (1 / |f p| - p.1) p)
      rw [h1] at h2
      simp only [OMA.S_mo_378576.translate, sub_add_cancel] at h2
      set t := 1 / |f p| with ht
      have htpos : 0 < t := by positivity
      have h3 : 1 / (1 + t ^ 2) ≤ 1 / t := by
        apply one_div_le_one_div_of_le htpos
        nlinarith [sq_nonneg (t - 1)]
      have h4 : 1 / t = |f p| := by
        rw [ht]; field_simp
      linarith
    have hf0 : f = fun _ => 0 := funext hzero
    have h0 := hM (0, 0) (by rw [hf0]; simp)
    have h1 := (h0 (0, 1)).mp (by
      intro w
      rw [hf0]
      simp)
    norm_num at h1
