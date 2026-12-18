import OMAStatements.S_mo_364548

namespace OMA.P_mo_364548
open OMA.S_mo_364548

theorem anti_prod {d : ℕ} (y : End d) : ∀ (L : List (End d)), (∀ x ∈ L, y * x = -(x * y)) →
    y * L.prod = ((-1 : ℂ) ^ L.length) • (L.prod * y)
  | [], _ => by simp
  | x :: L, h => by
    rw [List.prod_cons, ← mul_assoc, h x (by simp), neg_mul, mul_assoc,
      anti_prod y L (fun z hz => h z (by simp [hz]))]
    simp [pow_succ, mul_assoc]

theorem blade_anti {n d : ℕ} (c : Fin n → End d) (y : End d) (s : Finset (Fin n))
    (h : ∀ j ∈ s, y * c j = -(c j * y)) :
    y * blade c s = ((-1 : ℂ) ^ s.card) • (blade c s * y) := by
  unfold blade
  rw [anti_prod y _ (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact h j ((Finset.mem_sort _).1 hj))]
  simp

theorem vanish {n d : ℕ} (c : Fin n → End d) (g b : End d) (hgg : g * g = 1)
    (hcc : ∀ j, c j * c j = -1) (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (hg : ∀ j, g * c j = -(c j * g)) (hb : ∀ j, c j * b = (g * b * g) * c j)
    (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s) :
    Matrix.trace (g * (blade c s * b)) = 0 := by
  set ε : ℂ := (-1 : ℂ) ^ s.card
  set B := blade c s
  have hε : ε * ε = 1 := by simp only [ε, ← mul_pow]; norm_num
  have hcB : c j * B = ε • (B * c j) :=
    blade_anti c (c j) s fun i hi => hanti j i (fun h => hj (h ▸ hi))
  have hgB : g * B = ε • (B * g) := blade_anti c g s fun i _ => hg i
  have hBg : B * g = ε • (g * B) := by rw [hgB, smul_smul, hε, one_smul]
  -- tr X = -tr(c X c)
  have e1 : Matrix.trace (g * (B * b)) = -Matrix.trace (c j * (g * (B * b)) * c j) := by
    rw [mul_assoc (c j), Matrix.trace_mul_comm (c j), mul_assoc _ (c j) (c j), hcc, mul_neg,
      mul_one, Matrix.trace_neg, neg_neg]
  have e2 : c j * (g * (B * b)) * c j = ε • (g * (B * (g * (b * g)))) := by
    calc c j * (g * (B * b)) * c j = (c j * g) * (B * (b * c j)) := by simp only [mul_assoc]
      _ = -(g * ((c j * B) * (b * c j))) := by
          rw [← neg_eq_iff_eq_neg.2 (hg j)]; simp only [neg_mul, mul_assoc]
      _ = -(ε • (g * (B * ((c j * b) * c j)))) := by
          rw [hcB]; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = ε • (g * (B * (g * (b * g)))) := by
          rw [hb]; simp only [mul_assoc, hcc, mul_neg, mul_one, smul_neg, neg_neg]
  have e3 : Matrix.trace (g * (B * (g * (b * g)))) = ε * Matrix.trace (g * (B * b)) := by
    rw [Matrix.trace_mul_comm g, show B * (g * (b * g)) * g = (B * g) * b by
      simp only [mul_assoc, hgg, mul_one], hBg, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      mul_assoc]
  rw [e2, Matrix.trace_smul, smul_eq_mul, e3] at e1
  linear_combination e1 / 2 - (Matrix.trace (g * (B * b)) / 2) * hε

end OMA.P_mo_364548

/-- Expand by linearity; for s ≠ univ pick j ∉ s and conjugate the trace by c_j to get
tr(g c_s b) = -tr(g c_s b); the top term matches since (-2i)·(1/2)·i = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_364548.main := by
  open OMA.S_mo_364548 OMA.P_mo_364548 in
  intro m d c g b hgg hcc hanti hg hb a
  have hL : supertrace g (cliffordAction c a * b) =
      ∑ s, a s * Matrix.trace (g * (blade c s * b)) := by
    simp only [supertrace, cliffordAction, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
      smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  rw [hL, Finset.sum_eq_single Finset.univ (fun s _ hs => by
      obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
        by_contra h; exact hs (Finset.eq_univ_iff_forall.2 (by simpa using h))
      rw [vanish c g b hgg hcc hanti hg hb s j hj, mul_zero]) (by simp)]
  simp only [berezin, relativeSupertrace, supertrace, chirality, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  have h1 : (-2 * Complex.I) ^ m * (2⁻¹ ^ m * Complex.I ^ m) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have : -2 * Complex.I * (2⁻¹ * Complex.I) = 1 := by
      ring_nf; rw [Complex.I_sq]; norm_num
    rw [this, one_pow]
  linear_combination (-(a Finset.univ * Matrix.trace (g * (blade c Finset.univ * b)))) * h1
