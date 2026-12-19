import OMAStatements.S_mo_416991
import Mathlib

/-- Forward: h t u := F t u 1; backward: F t u x := h t u * x with inverse x ↦ (h t u)⁻¹ * x. -/
theorem OMA.solution : type_of% @OMA.S_mo_416991.main := by
  intro B R G U mul one inv res lift hassoc honel honer hinvl hinvr hres1 hresm c d _hc _hd
  constructor
  · rintro ⟨F, hF1, hF2, hF3, _hF4⟩
    refine ⟨fun t u => F t u (one t), ?_, ?_⟩
    · intro s t r u
      show res s t r (F t u (one t)) = F s (lift s t r u) (one s)
      rw [hF2, hres1]
    · intro t u v
      show mul t (F t u (one t)) (c t u v) = mul t (d t u v) (F t v (one t))
      rw [← hF1, honel, ← hF3, honer]
  · rintro ⟨h, hh1, hh2⟩
    refine ⟨fun t u x => mul t (h t u) x, ?_, ?_, ?_, ?_⟩
    · intro t u x y
      exact (hassoc t _ _ _).symm
    · intro s t r u x
      show res s t r (mul t (h t u) x) = mul s (h s (lift s t r u)) (res s t r x)
      rw [hresm, hh1]
    · intro t u v x
      show mul t (h t u) (mul t (c t u v) x) = mul t (d t u v) (mul t (h t v) x)
      rw [← hassoc, hh2, hassoc]
    · intro t u
      refine ⟨fun x => mul t (inv t (h t u)) x, ?_, ?_⟩
      · intro x
        show mul t (inv t (h t u)) (mul t (h t u) x) = x
        rw [← hassoc, hinvl, honel]
      · intro x
        show mul t (h t u) (mul t (inv t (h t u)) x) = x
        rw [← hassoc, hinvr, honel]
