import OMAStatements.S_mo_461286

namespace OMA.P_mo_461286
open OMA.S_mo_461286

/-- Data with two untwistable classes and all Satake parameters zero. -/
noncomputable def D : HigherRankData where
  classes := fun _ => Bool
  twist := fun _ b => b
  unramified := fun _ _ => True
  satake := fun _ _ _ => 0

/-- Equal to 1 except at s = 1. -/
noncomputable def F (s : ℂ) : ℂ := if s = 1 then 0 else 1

theorem F_ev (x : ℂ) : F =ᶠ[nhdsWithin x {x}ᶜ] fun _ => (1 : ℂ) := by
  by_cases hx : x = 1
  · subst hx
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [F, show s ≠ 1 from hs]
  · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hx)] with s hs
    simp [F, hs]

end OMA.P_mo_461286

open OMA.S_mo_461286 OMA.P_mo_461286 in
/-- Counterexample data: two distinct classes with trivial twist and zero Satake parameters give
all local factors 1, so a function equal to 1 off s = 1 but 0 at s = 1 is a meromorphic
continuation that is not analytic at s = 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  have := @h D 1 1 (show CuspidalClass D 1 from true) (show CuspidalClass D 1 from false)
    (by intro hh t; cases hh; simp [twist, D]; exact fun e => Bool.true_eq_false_eq_False (show true = false from e)) ∅ (fun _ _ => ⟨trivial, trivial⟩) F
    ⟨fun x _ => (MeromorphicAt.const (1 : ℂ) x).congr (F_ev x).symm, 2, fun s hs => by
      have hs1 : s ≠ 1 := by
        rintro rfl; norm_num at hs
      have hF : F s = 1 := by simp [F, hs1]
      rw [hF]
      have hl : ∀ p : {p : Nat.Primes // p ∉ (∅ : Finset Nat.Primes)},
          localFactor D (show CuspidalClass D 1 from true) (show CuspidalClass D 1 from false)
            p.val s = 1 := by
        intro p
        simp [localFactor, satake, D]
      simp only [hl]
      exact hasProd_one⟩ 1 (by simp)
  have hc := this.continuousAt
  have h1 : Filter.Tendsto F (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
    tendsto_const_nhds.congr' (F_ev 1).symm
  have h0 : Filter.Tendsto F (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    simpa [F] using this
  exact one_ne_zero (tendsto_nhds_unique h1 h0)
