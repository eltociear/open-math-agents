import OMAStatements.S_mo_424855
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped TensorProduct

namespace OMA.P_mo_424855
open OMA.S_mo_424855

abbrev V := Fin 2 → ℂ
abbrev T := V ⊗[ℂ] V

noncomputable def bb : Module.Basis (Fin 2 × Fin 2) ℂ T :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

noncomputable def e : T ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) := bb.equivFun

theorem e_tmul (x y : V) (p : Fin 2 × Fin 2) : e (x ⊗ₜ y) p = x p.1 * y p.2 := by
  obtain ⟨i, j⟩ := p
  simp only [e, bb, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr]
  ring

theorem e_map (f g : V →ₗ[ℂ] V) (t : T) (i j : Fin 2) :
    e (TensorProduct.map f g t) (i, j) =
      ∑ a : Fin 2, ∑ b : Fin 2, f (fun k => if a = k then 1 else 0) i *
        g (fun k => if b = k then 1 else 0) j * e t (a, b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, e_tmul, LinearMap.pi_apply_eq_sum_univ f x,
      LinearMap.pi_apply_eq_sum_univ g y]
    simp only [Fin.sum_univ_two, e_tmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]

theorem e_comm (t : T) (i j : Fin 2) :
    e (TensorProduct.comm ℂ V V t) (i, j) = e t (j, i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [e_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem zero_iff (x : T) : x = 0 ↔ ∀ i j : Fin 2, e x (i, j) = 0 := by
  constructor
  · rintro rfl i j; simp
  · intro h
    apply e.injective
    funext p
    rw [map_zero]
    exact h p.1 p.2

theorem fr {k : ℕ} (W : Submodule ℂ T) (L : (Fin k → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ))
    (hL : Function.Injective L) (h : ∀ t, t ∈ W ↔ ∃ a, L a = e t) :
    Module.finrank ℂ W = k := by
  rw [← LinearEquiv.finrank_map_eq e W]
  have : W.map (e : T →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ)) = LinearMap.range L := by
    ext v
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply, LinearMap.mem_range]
  rw [this, LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]

theorem mem_sym (t : T) : t ∈ sym2Space ↔ e t (0, 1) = e t (1, 0) := by
  unfold sym2Space
  rw [LinearMap.mem_ker, zero_iff]
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
    Pi.sub_apply, e_comm, sub_eq_zero, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨_, h⟩, _⟩; exact h.symm
  · intro h; exact ⟨⟨trivial, h.symm⟩, ⟨h, trivial⟩⟩

noncomputable def L3 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun a p := ![![a 0, a 1], ![a 1, a 2]] p.1 p.2
  map_add' a b := by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  map_smul' c a := by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

theorem L3_inj : Function.Injective L3 := by
  intro a b h
  have h1 := congrFun h (0, 0); have h2 := congrFun h (0, 1); have h3 := congrFun h (1, 1)
  simp [L3] at h1 h2 h3
  funext k; fin_cases k <;> simp [h1, h2, h3]

theorem finrank_sym : Module.finrank ℂ sym2Space = 3 := by
  apply fr _ L3 L3_inj
  intro t
  rw [mem_sym]
  constructor
  · intro h
    refine ⟨![e t (0, 0), e t (0, 1), e t (1, 1)], ?_⟩
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [L3, h]
  · rintro ⟨a, ha⟩
    rw [← ha]; simp [L3]

noncomputable def L1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun a p := ![![a 0, 0], ![0, 0]] p.1 p.2
  map_add' a b := by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  map_smul' c a := by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

theorem L1_inj : Function.Injective L1 := by
  intro a b h
  have h1 := congrFun h (0, 0)
  simp [L1] at h1
  funext k; fin_cases k; simp [h1]

noncomputable def L2 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun a p := ![![a 0, 0], ![0, a 1]] p.1 p.2
  map_add' a b := by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  map_smul' c a := by
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

theorem L2_inj : Function.Injective L2 := by
  intro a b h
  have h1 := congrFun h (0, 0); have h2 := congrFun h (1, 1)
  simp [L2] at h1 h2
  funext k; fin_cases k <;> simp [h1, h2]

noncomputable def LV : (Fin 1 → ℂ) →ₗ[ℂ] V where
  toFun a := ![a 0, 0]
  map_add' a b := by
    funext i; fin_cases i <;> simp
  map_smul' c a := by
    funext i; fin_cases i <;> simp

theorem LV_inj : Function.Injective LV := by
  intro a b h
  have h1 := congrFun h 0
  simp [LV] at h1
  funext k; fin_cases k; simp [h1]

theorem frV (W : Submodule ℂ V) (h : ∀ v, v ∈ W ↔ v 1 = 0) : Module.finrank ℂ W = 1 := by
  have : W = LinearMap.range LV := by
    ext v
    rw [h, LinearMap.mem_range]
    constructor
    · intro hv
      refine ⟨![v 0], ?_⟩
      funext i; fin_cases i <;> simp [LV, hv]
    · rintro ⟨a, rfl⟩; simp [LV]
  rw [this, LinearMap.finrank_range_of_inj LV_inj, Module.finrank_fin_fun]

theorem e_mono (N : V →ₗ[ℂ] V) (t : T) (i j : Fin 2) :
    e (sym2Monodromy N t) (i, j) =
      e (TensorProduct.map N LinearMap.id t) (i, j) +
        e (TensorProduct.map LinearMap.id N t) (i, j) := by
  simp [sym2Monodromy]

theorem cond_E (I : Type*) [Group I] :
    localConductor2 (trivialInertia I) steinbergMonodromy = 1 := by
  unfold localConductor2
  rw [frV]
  · simp
  · intro v
    simp [Submodule.mem_inf, Submodule.mem_iInf, trivialInertia, steinbergMonodromy,
      funext_iff, Fin.forall_fin_two]

theorem cond_F (I : Type*) [Group I] (ψ : I →* ℂ) (hψ : ∃ g, ψ g ≠ 1) :
    localConductor2 (principalSeriesInertia ψ) 0 = 1 := by
  unfold localConductor2
  rw [frV]
  · simp
  · intro v
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.zero_apply,
      true_and, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    obtain ⟨g0, hg0⟩ := hψ
    constructor
    · intro h
      have h1 : ψ g0 * v 1 = v 1 := by
        have := congrFun (h g0) 1
        exact this
      have h2 : (ψ g0 - 1) * v 1 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg0)
    · intro h1 g
      funext i; fin_cases i <;> simp [principalSeriesInertia, h1]

theorem cond_C (I : Type*) [Group I] (χ : I →* ℂ) (hχ : ∃ g, χ g ≠ 1) :
    sym2Conductor (trivialInertia I) 0 χ = 3 := by
  unfold sym2Conductor
  rw [finrank_sym]
  have hb : (sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
      ⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (trivialInertia I g) (trivialInertia I g) -
        LinearMap.id)) = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    obtain ⟨g0, hg0⟩ := hχ
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at ht
    have h := ht.2 g0
    simp only [trivialInertia, MonoidHom.one_apply, TensorProduct.map_one, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.id_apply] at h
    have h'' : χ g0 • t = (1 : ℂ) • t := by rw [one_smul]; exact sub_eq_zero.mp h
    rw [Submodule.mem_bot]
    by_contra ht0
    exact hg0 (smul_left_injective ℂ ht0 h'')
  rw [hb, finrank_bot]

theorem cond_B (I : Type*) [Group I] (χ : I →* ℂ) (hχ : ∀ g, χ g = 1) :
    sym2Conductor (trivialInertia I) steinbergMonodromy χ = 2 := by
  unfold sym2Conductor
  rw [finrank_sym, fr _ L1 L1_inj]
  intro t
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_sym]
  simp only [trivialInertia, MonoidHom.one_apply, TensorProduct.map_one, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.id_apply, hχ, one_smul, sub_self,
    forall_const, and_true]
  rw [zero_iff]
  simp only [e_mono, e_map, Fin.forall_fin_two, Fin.sum_univ_two]
  simp [steinbergMonodromy]
  constructor
  · rintro ⟨h01, h1, h2⟩
    have h10 : e t (1, 0) = 0 := by
      have h3 : (2 : ℂ) * e t (1, 0) = 0 := by
        rw [two_mul]; nth_rewrite 2 [← h01]; exact h1
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    rw [h10] at h01
    refine ⟨![e t (0, 0)], ?_⟩
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [L1, h10, h01, h2]
  · rintro ⟨a, ha⟩; rw [← ha]; simp [L1]

theorem memD (I : Type*) [Group I] (ψ χ : I →* ℂ) (hχ : ∀ g, χ g = 1) (t : T) :
    t ∈ (sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
      ⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (principalSeriesInertia ψ g)
        (principalSeriesInertia ψ g) - LinearMap.id)) ↔
    (e t (0, 1) = e t (1, 0) ∧ ∀ g, (ψ g * e t (0, 1) - e t (0, 1) = 0 ∧
      ψ g * e t (1, 0) - e t (1, 0) = 0 ∧ ψ g * ψ g * e t (1, 1) - e t (1, 1) = 0)) := by
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_sym]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hχ, one_smul]
  simp only [zero_iff]
  simp only [e_mono, e_map, Fin.forall_fin_two, Fin.sum_univ_two, map_sub, Pi.sub_apply]
  simp [principalSeriesInertia]

theorem cancel (z c : ℂ) (hz : z ≠ 1) (h : z * c - c = 0) : c = 0 := by
  have h2 : (z - 1) * c = 0 := by rw [sub_mul, one_mul]; exact h
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hz)

theorem cond_D1 (I : Type*) [Group I] (ψ χ : I →* ℂ) (hχ : ∀ g, χ g = 1) (hψ : ∃ g, ψ g ≠ 1)
    (hq : ∀ g, ψ g ^ 2 = 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ = 1 := by
  unfold sym2Conductor
  rw [finrank_sym, fr _ L2 L2_inj]
  intro t
  rw [memD I ψ χ hχ]
  obtain ⟨g0, hg0⟩ := hψ
  constructor
  · rintro ⟨h01, h⟩
    have h1 : e t (0, 1) = 0 := cancel _ _ hg0 (h g0).1
    have h2 : e t (1, 0) = 0 := cancel _ _ hg0 (h g0).2.1
    refine ⟨![e t (0, 0), e t (1, 1)], ?_⟩
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [L2, h1, h2]
  · rintro ⟨a, ha⟩
    rw [← ha]
    refine ⟨by simp [L2], fun g => ?_⟩
    have := hq g
    rw [sq] at this
    simp [L2, this]

theorem cond_D2 (I : Type*) [Group I] (ψ χ : I →* ℂ) (hχ : ∀ g, χ g = 1) (hψ : ∃ g, ψ g ≠ 1)
    (hq : ∃ g, ψ g ^ 2 ≠ 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ = 2 := by
  unfold sym2Conductor
  rw [finrank_sym, fr _ L1 L1_inj]
  intro t
  rw [memD I ψ χ hχ]
  obtain ⟨g0, hg0⟩ := hψ
  obtain ⟨g1, hg1⟩ := hq
  constructor
  · rintro ⟨h01, h⟩
    have h1 : e t (0, 1) = 0 := cancel _ _ hg0 (h g0).1
    have h2 : e t (1, 0) = 0 := cancel _ _ hg0 (h g0).2.1
    have h3 : e t (1, 1) = 0 := cancel _ _ (by rw [← sq]; exact hg1) (h g1).2.2
    refine ⟨![e t (0, 0)], ?_⟩
    funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [L1, h1, h2, h3]
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact ⟨by simp [L1], fun g => by simp [L1]⟩

theorem gc (N M a b : ℕ) (hN : N.Prime) (hM : Squarefree M) (hc : Nat.Coprime N M) :
    globalConductor N M a b = N ^ a * M ^ b := by
  unfold globalConductor
  have hM0 : M ≠ 0 := hM.ne_zero
  rw [Nat.primeFactors_mul hN.ne_zero hM0, hN.primeFactors]
  have hd : Disjoint ({N} : Finset ℕ) M.primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hm
    have h1 : N ∣ M := Nat.dvd_of_mem_primeFactors hm
    have h2 : N ∣ Nat.gcd N M := Nat.dvd_gcd dvd_rfl h1
    rw [hc] at h2
    exact hN.one_lt.ne' (Nat.dvd_one.mp h2)
  rw [Finset.prod_union hd, Finset.prod_singleton, if_pos rfl]
  congr 1
  rw [← Nat.prod_primeFactors_of_squarefree hM, ← Finset.prod_pow]
  · refine Finset.prod_congr (by rw [Nat.prod_primeFactors_of_squarefree hM]) fun p hp => ?_
    rw [if_neg]
    rintro rfl
    exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) hp

end OMA.P_mo_424855

open OMA.P_mo_424855 in
theorem OMA.solution : type_of% @OMA.S_mo_424855.main := by
  intro N M hN hM hc I_N I_M _ _ χ_N hχN χ_M hχM ψ hψ
  have hM0 : M ≠ 0 := hM.ne_zero
  have hMp : 0 < M ^ 3 := by positivity
  have hN2 := hN.two_le
  have hlt : N * M ^ 3 < N ^ 2 * M ^ 3 := by
    apply Nat.mul_lt_mul_of_pos_right _ hMp
    nlinarith
  rw [cond_B I_N χ_N hχN, cond_C I_M χ_M hχM, cond_B I_N 1 (fun _ => rfl), cond_E,
    cond_F I_N ψ hψ, gc N M _ _ hN hM hc, gc N 1 _ _ hN squarefree_one (Nat.coprime_one_right N)]
  refine ⟨rfl, rfl, rfl, by simp, rfl, hlt.ne', rfl, ?_⟩
  by_cases hq : ∀ g, ψ g ^ 2 = 1
  · rw [cond_D1 I_N ψ χ_N hχN hψ hq, gc N M _ _ hN hM hc, pow_one]
    refine ⟨⟨fun _ => hq, fun _ => rfl⟩, ⟨fun h => absurd h hlt.ne, ?_⟩⟩
    rintro ⟨g, hg⟩; exact absurd (hq g) hg
  · push Not at hq
    rw [cond_D2 I_N ψ χ_N hχN hψ hq, gc N M _ _ hN hM hc]
    exact ⟨⟨fun h => absurd h hlt.ne', fun h => absurd (h hq.choose) hq.choose_spec⟩,
      ⟨fun _ => hq, fun _ => rfl⟩⟩
