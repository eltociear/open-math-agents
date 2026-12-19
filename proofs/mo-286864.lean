import OMAStatements.S_mo_286864
import Mathlib.Tactic.Cases

namespace OMA.P_mo_286864
open OMA.S_mo_286864

lemma mul_zero' (A : F2Alg) (x : A.carrier) : A.mul x A.zero = A.zero := by
  have h := A.left_distrib x A.zero A.zero
  rw [A.zero_add, A.add_self] at h
  exact h

lemma times_gen (A : F2Alg) : times A (gen A) (gen A) = (A.zero, A.zero) := by
  unfold times gen
  rw [mul_zero', A.mul_comm A.zero A.one, A.one_mul, A.zero_add]

def epsF (x : D dualF2Alg) : D dualF2Alg :=
  (dualF2Alg.add x.1 (dualF2Alg.mul x.2 dualEps), x.2)

def epsAuto : Auto dualF2Alg where
  f := epsF
  inv := epsF
  left := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  right := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  scalar := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  add := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl
  mul := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl

end OMA.P_mo_286864

open OMA.S_mo_286864 OMA.P_mo_286864 in
/-- g(ε)² = g(ε²) = g(0) = 0; homomorphisms carry ε to ε; on 𝔽₂[ε] use δ ↦ ε + δ. -/
theorem OMA.solution : type_of% @OMA.S_mo_286864.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A g
    have h1 := g.mul (gen A) (gen A)
    rw [times_gen, g.scalar] at h1
    have h2 := congrArg Prod.fst h1
    exact h2.symm
  · intro A B u g h H
    have h1 := H (gen A)
    unfold entry
    have hg : ((u.f (gen A).1, u.f (gen A).2) : D B) = gen B := by
      unfold gen
      rw [u.zero, u.one]
    rw [hg] at h1
    rw [h1]
  · refine ⟨epsAuto, ?_⟩
    intro h
    cases h
