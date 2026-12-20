import OMAStatements.S_mo_445349
open OMA.S_mo_445349

namespace OMA.P_mo_445349
open MeasureTheory
open scoped InnerProductSpace ContDiff

theorem sigma_const (n k : ℕ) (t : ℝ) :
    sigma (n := n) k (fun _ => t) = (n.choose k : ℝ) * t ^ k := by
  unfold sigma
  rw [Finset.sum_congr rfl (g := fun _ => t ^ k)]
  · simp [Finset.card_powersetCard]
  · intro s hs
    rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]

theorem sigma_pos {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : 0 < t) :
    0 < sigma (n := n) k (fun _ => t) := by
  rw [sigma_const]
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  positivity

theorem mem_gamma {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : 0 < t) :
    (fun _ => t) ∈ gamma n k := by
  unfold gamma
  have hpc : IsPreconnected ((fun s : ℝ => fun _ : Fin n => s) '' Set.uIcc t 1) :=
    isPreconnected_uIcc.image _ (by fun_prop)
  refine hpc.subset_connectedComponentIn ⟨1, Set.right_mem_uIcc, rfl⟩ ?_ ⟨t, Set.left_mem_uIcc, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  have : 0 < s := lt_of_lt_of_le (lt_min ht one_pos) hs.1
  exact sigma_pos hk this

theorem solves_const {n k : ℕ} (hk : k ≤ n) {c : ℝ} (hc : 0 < c) :
    Solves k (fun _ : Sphere n => sigma (n := n) k (fun _ => (1 / 2) / metricScale n c))
      (fun _ => c) := by
  refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, fun p => ?_⟩
  have : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hp : (p : Ambient n) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hr : Module.finrank ℝ (Tangent p) = n := Submodule.finrank_orthogonal_span_singleton hp
  refine ⟨(stdOrthonormalBasis ℝ (Tangent p)).reindex (finCongr hr), fun _ => (1 / 2) / metricScale n c,
    fun i j => ?_, mem_gamma hk ?_, rfl⟩
  · have hms : 0 < metricScale n c := Real.rpow_pos_of_pos hc _
    have hd : fderiv ℝ (fun _ : Ambient n => c) = 0 := by ext x; simp
    have h0 : ∀ q : ↥(Tangent p) →L[ℝ] ℝ, q = 0 → ‖q‖ = 0 := fun q hq => by
      rw [hq]; exact ContinuousLinearMap.opNorm_zero
    simp only [schouten, hd]
    rw [h0 _ (by ext; simp)]
    simp
    field_simp
  · exact div_pos (by norm_num) (Real.rpow_pos_of_pos hc _)

end OMA.P_mo_445349

open OMA.P_mo_445349 in
/-- Constant conformal factors c solve the equation with constant K = C(n,k) (2 c^(4/(n-2)))^(-k); a kernel would make c linear in K, which fails comparing c = 1 and c = 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_445349.main := by
  intro n k hn hk hkn μ ⟨G, hG⟩
  obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (x := (0 : Ambient n)) (r := 1)).mpr zero_le_one
  let p0 : Sphere n := ⟨x0, hx0⟩
  have h1 := (hG _ _ (solves_const hkn one_pos) p0).2
  have h2 := (hG _ _ (solves_const hkn two_pos) p0).2
  simp only [MeasureTheory.integral_mul_const, sigma_const] at h1 h2
  have hm1 : metricScale n 1 = 1 := by simp [metricScale]
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs : 1 < metricScale n 2 := Real.one_lt_rpow (by norm_num) (by positivity)
  rw [hm1] at h1
  set s := metricScale n 2
  set I := ∫ y, G p0 y ∂μ
  have hsplit : (1 / 2 / s) ^ k = (1 / 2 / 1) ^ k * (1 / s) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have hle : (1 / s) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; linarith)
  have e : (2 : ℝ) = (I * ((n.choose k : ℝ) * (1 / 2 / 1) ^ k)) * (1 / s) ^ k :=
    h2.trans (by rw [hsplit]; ring)
  rw [← h1, one_mul] at e
  linarith
