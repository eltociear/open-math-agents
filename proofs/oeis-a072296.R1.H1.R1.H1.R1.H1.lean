import OMAReductions.R_oeis_a072296_R1_H1_R1_H1_R1
import Mathlib

/-! Explicit witnesses for each `n` in [61, 210], each checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H1_R1.H1 := by
  intro m h1 h2 h3
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 109, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 157, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 163, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨7, 173, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 193, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 199, by norm_num, by norm_num, by norm_num⟩
