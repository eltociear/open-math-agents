import OMAStatements.S_mo_314730
import Mathlib
/-- The braid slides make the hyperelliptic element central, so it acts trivially on curves and
the four terms cancel in pairs; distinctness is read off from the homology action, where it is `-1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_314730.main := by
  intro G _ e t ρ as hc h0 hup hdown he hm ht
  intro h g
  have hcomm : ∀ i, h * t i = t i * h := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · show (OMA.S_mo_314730.up t * OMA.S_mo_314730.down t) * t j.succ
          = t j.succ * (OMA.S_mo_314730.up t * OMA.S_mo_314730.down t)
      rw [as, ← hdown j, ← as (OMA.S_mo_314730.up t) (t j.castSucc) (OMA.S_mo_314730.down t),
        ← hup j, as]
  have hcen : ∀ y, h * y = y * h := hc h hcomm
  have hρh : ∀ v, ρ h v = OMA.S_mo_314730.trans 0 (OMA.S_mo_314730.trans 1
      (OMA.S_mo_314730.trans 2 (OMA.S_mo_314730.trans 3 (OMA.S_mo_314730.trans 4
      (OMA.S_mo_314730.trans 4 (OMA.S_mo_314730.trans 3 (OMA.S_mo_314730.trans 2
      (OMA.S_mo_314730.trans 1 (OMA.S_mo_314730.trans 0 v))))))))) := by
    intro v
    simp only [h, OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hm, ht]
  have hρg : ∀ v, ρ g v = OMA.S_mo_314730.trans 0 v := fun v => ht 0 v
  have hρhg : ∀ v, ρ (h * g) v = ρ h (OMA.S_mo_314730.trans 0 v) := by
    intro v; rw [hm, hρg]
  have v1 := hρh (1, 0, 0, 0)
  have v2 := hρh (0, 1, 0, 0)
  have g1 := hρg (1, 0, 0, 0)
  have g2 := hρg (0, 1, 0, 0)
  have hg1 := hρhg (1, 0, 0, 0)
  have hg2 := hρhg (0, 1, 0, 0)
  have e1 := he (1, 0, 0, 0)
  have e2 := he (0, 1, 0, 0)
  rw [hρh] at hg1 hg2
  simp only [OMA.S_mo_314730.trans] at v1 v2 g1 g2 hg1 hg2
  norm_num at v1 v2 g1 g2 hg1 hg2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh; rw [hh, e1] at v1; simp at v1
  · intro hh; rw [hh, e2] at g2; simp at g2
  · intro hh; rw [hh, e2] at hg2; simp at hg2
  · intro hh; rw [hh, g1] at v1; simp at v1
  · intro hh; rw [hh, hg2] at v2; simp at v2
  · intro hh; rw [hh, hg1] at g1; simp at g1
  · intro C tw act htw hcan hact hcomp x
    have hx : ∀ x, act h x = x := by
      intro x
      apply htw
      apply hcan _ _ h
      rw [hact, hcen]
    have hhg : act (h * g) x = act g x := by rw [hcomp, hx]
    refine ⟨hx x, hhg, fun P => ?_⟩
    rw [hx x, hhg]
    simp
