import OMAStatements.S_mo_405605

namespace OMA.P_mo_405605

open CategoryTheory OMA.S_mo_405605

theorem torsion_pow_smul {A : Type*} [AddCommGroup A] (p k m : ℕ) (hm : k ≤ m) (y : A)
    (hy : p ^ k • y = 0) : p ^ m • y = 0 := by
  rw [show p ^ m = p ^ (m - k) * p ^ k by rw [← pow_add]; congr 1; omega, mul_smul, hy,
    smul_zero]

end OMA.P_mo_405605

/-- Reduction lands in a p-nilpotent ring, so its image is p-power torsion; and on p-power torsion
  groups p acts bijectively on compatible sequences, with p^k y in the Tate submodule. -/
theorem OMA.solution : type_of% @OMA.S_mo_405605.main := by
  intro p _ G hG R
  constructor
  · intro _ x n
    have hnil : IsNilpotent ((p : CommRingCat.of (R ⧸ Ideal.span {(p : R)} ^ n))) := by
      refine ⟨n, ?_⟩
      change ((Ideal.Quotient.mk (Ideal.span {(p : R)} ^ n)) (p : R)) ^ n = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
    obtain ⟨L, _, hL2, hL3⟩ := hG _ hnil
    obtain ⟨k, hk⟩ := hL3 (OMA.S_mo_405605.reduction p G R n x)
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    rw [map_nsmul]
    exact OMA.P_mo_405605.torsion_pow_smul p k m hm _ (hL2 k _ hk)
  · intro hnil
    obtain ⟨L, _, hL2, hL3⟩ := hG R hnil
    have hz : ∀ (k : ℕ) (a : G.obj R), ((p : ℤ) ^ k) • a = (p ^ k) • a := by
      intro k a
      rw [← natCast_zsmul]; push_cast; rfl
    have hp : IsUnit (algebraMap ℤ (Module.End ℤ (OMA.S_mo_405605.cover p (G.obj R))) (p : ℤ)) := by
      rw [Module.End.isUnit_iff]
      constructor
      · intro y z h
        apply Subtype.ext
        funext n
        have h1 := congrArg (fun w : OMA.S_mo_405605.cover p (G.obj R) => w.1 (n + 1)) h
        simp only [Module.algebraMap_end_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
          natCast_zsmul] at h1
        rw [← y.2 n, ← z.2 n, h1]
      · intro y
        refine ⟨⟨fun n => y.1 (n + 1), fun n => y.2 (n + 1)⟩, ?_⟩
        apply Subtype.ext
        funext n
        simp only [Module.algebraMap_end_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
          natCast_zsmul]
        exact y.2 n
    constructor
    · rintro ⟨_, k, rfl⟩
      rw [map_pow]
      exact hp.pow k
    · intro y
      obtain ⟨k, hk⟩ := hL3 (y.1 0)
      have hmem : ((p : ℤ) ^ k • y) ∈ OMA.S_mo_405605.tate p (G.obj R) := by
        rw [OMA.S_mo_405605.tate, LinearMap.mem_ker]
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          Submodule.coe_smul, LinearMap.coe_proj, Function.eval, Pi.smul_apply]
        rw [hz]
        exact hL2 k _ hk
      exact ⟨(⟨_, hmem⟩, ⟨(p : ℤ) ^ k, k, rfl⟩), rfl⟩
    · intro x1 x2 h
      exact ⟨1, by rw [Subtype.val_injective h]⟩
