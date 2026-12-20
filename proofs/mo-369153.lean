import OMAStatements.S_mo_369153

namespace OMA.P_mo_369153
open OMA.S_mo_369153

theorem deg_eq {R : Type} [Zero R] {d e : Int} (a : ChartIso (R:=R) d e) : d = e := by
  rcases Int.lt_trichotomy d e with h | h | h
  · exfalso
    have := a.invGlue e
    rw [Int.sub_self, a.invBZero _ (by omega)] at this
    exact a.invAUnit this
  · exact h
  · exfalso
    have := a.glue d
    rw [Int.sub_self, a.bZero _ (by omega)] at this
    exact a.aUnit this

theorem coeff {R : Type} [Zero R] {d e : Int} (a : ChartIso (R:=R) d e) (i : Int) : a.a i = a.b i := by
  have h := a.glue (i + d)
  have hde := deg_eq a
  have h1 : i + d - d = i := by omega
  have h2 : i + d - e = i := by omega
  rw [h1, h2] at h
  exact h

end OMA.P_mo_369153

/-- Gluing forces equal shifts via the support conditions at index 0 of the unit and inverse, after which the terms transport identically; a nonzero element in degree above any bound contradicts injectivity into trivial groups. -/
theorem OMA.solution : type_of% @OMA.S_mo_369153.main := by
  intro R _ u hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d e a
    refine ⟨OMA.P_mo_369153.deg_eq a, OMA.P_mo_369153.coeff a 0, fun i hi => ?_⟩
    have hc := OMA.P_mo_369153.coeff a i
    rcases Int.lt_or_gt_of_ne hi with h | h
    · have := a.aZero i h
      exact ⟨this, hc ▸ this⟩
    · have := a.bZero i h
      exact ⟨hc ▸ this, this⟩
  · refine ⟨fun {d e} a i x => Subtype.mk x.1 (fun h => x.2 (by rw [OMA.P_mo_369153.deg_eq a]; exact h)),
      fun a i x => rfl, fun a b c i x => rfl⟩
  · intro d i h x
    exact x.2 h
  · intro d
    exact ⟨fun x => Subtype.mk x (fun h => absurd rfl h), fun x => rfl⟩
  · rintro B H hH ⟨φ, hφ⟩
    have h1 := hH (B+1) (B+1) (by omega) (φ (B+1) (B+1) (Subtype.mk u (fun h => absurd rfl h)))
      (φ (B+1) (B+1) (Subtype.mk 0 (fun _ => rfl)))
    have h2 := congrArg Subtype.val (hφ _ _ _ _ h1)
    exact hu h2
