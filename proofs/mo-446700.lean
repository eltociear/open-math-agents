import OMAStatements.S_mo_446700
namespace OMA.P_mo_446700

lemma sign_const (φ : unitInterval → ℝ) (hφ : Continuous φ) (h0 : ∀ t, φ t ≠ 0) :
    (φ 0 < 0 ↔ φ 1 < 0) := by
  have hc : IsPreconnected (Set.range φ) := isPreconnected_range hφ
  constructor
  · intro ha
    by_contra hb
    have hb' : 0 < φ 1 := lt_of_le_of_ne (not_lt.mp hb) (h0 1).symm
    obtain ⟨t, ht⟩ := hc.Icc_subset (Set.mem_range_self 0) (Set.mem_range_self 1)
      ⟨ha.le, hb'.le⟩
    exact h0 t ht
  · intro hb
    by_contra ha
    have ha' : 0 < φ 0 := lt_of_le_of_ne (not_lt.mp ha) (h0 0).symm
    obtain ⟨t, ht⟩ := hc.Icc_subset (Set.mem_range_self 1) (Set.mem_range_self 0)
      ⟨hb.le, ha'.le⟩
    exact h0 t ht

def psi : ℝˣ ⧸ (⊥ : Subgroup ℝˣ) → ℝ :=
  Quotient.lift (fun u : ℝˣ => (u : ℝ)) (by
    intro a b h
    have h' : a⁻¹ * b ∈ (⊥ : Subgroup ℝˣ) := QuotientGroup.leftRel_apply.mp h
    rw [Subgroup.mem_bot, inv_mul_eq_one] at h'
    rw [h'])

lemma psi_cont : Continuous psi := Units.continuous_val.quotient_lift _

lemma psi_mk (u : ℝˣ) : psi (QuotientGroup.mk u) = (u : ℝ) := rfl

lemma psi_ne (x : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) : psi x ≠ 0 := by
  induction x using QuotientGroup.induction_on with
  | H u => rw [psi_mk]; exact u.ne_zero

end OMA.P_mo_446700

/-- Counterexample: G = ℝˣ, H = ⊥; translation by a negative unit moves the identity coset across
the gap at 0, so it is not homotopic to a map fixing the identity coset. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446700.main) := by
  intro h
  have hcl : IsClosed ((⊥ : Subgroup ℝˣ) : Set ℝˣ) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  obtain ⟨g, hg, f, hf1, ⟨F⟩⟩ := h ℝ ℝˣ ⊥ hcl (ZerothHomotopy.mk (-1))
  have hj : Joined g (-1) := Quotient.exact hg
  have hgneg : (g : ℝ) < 0 := by
    let γ := hj.somePath
    have := OMA.P_mo_446700.sign_const (fun t => ((γ t : ℝˣ) : ℝ)) (Units.continuous_val.comp γ.continuous)
      (fun t => (γ t).ne_zero)
    simp only [Path.source, Path.target] at this
    exact this.mpr (by norm_num)
  have := OMA.P_mo_446700.sign_const (fun t => OMA.P_mo_446700.psi (F (t, QuotientGroup.mk 1)))
    (OMA.P_mo_446700.psi_cont.comp (F.continuous.comp (Continuous.prodMk_left _))) (fun t => OMA.P_mo_446700.psi_ne _)
  simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one, hf1] at this
  have h0 : OMA.P_mo_446700.psi (OMA.S_mo_446700.leftTranslation ⊥ g (QuotientGroup.mk 1)) = (g : ℝ) := by
    change OMA.P_mo_446700.psi (QuotientGroup.mk (g * 1)) = _
    rw [mul_one, OMA.P_mo_446700.psi_mk]
  rw [h0, OMA.P_mo_446700.psi_mk] at this
  have := this.mp hgneg
  norm_num at this
