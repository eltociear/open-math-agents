import OMAStatements.S_mo_187855
import Mathlib

/-- Skew-symmetry is algebra, the derivative formula is the product rule applied twice, and Abel's identity is a linear combination of the two ODEs. -/
theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hf' hg'
  have hW : deriv (OMA.S_mo_187855.wronskian f g) x
      = f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    have h1 : HasDerivAt (fun y => f y * deriv g y)
        (deriv f x * deriv g x + f x * deriv (deriv g) x) x := hf.hasDerivAt.mul hg'.hasDerivAt
    have h2 : HasDerivAt (fun y => deriv f y * g y)
        (deriv (deriv f) x * g x + deriv f x * deriv g x) x := hf'.hasDerivAt.mul hg.hasDerivAt
    have h3 : deriv (OMA.S_mo_187855.wronskian f g) x
        = (deriv f x * deriv g x + f x * deriv (deriv g) x)
          - (deriv (deriv f) x * g x + deriv f x * deriv g x) := (h1.sub h2).deriv
    rw [h3]
    ring
  refine ⟨by simp only [OMA.S_mo_187855.wronskian]; ring,
    by simp only [OMA.S_mo_187855.wronskian]; ring, hW, ?_⟩
  intro p q h1 h2
  rw [hW]
  simp only [OMA.S_mo_187855.wronskian]
  linear_combination f x * h2 - g x * h1
