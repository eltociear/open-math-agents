import OMAStatements.S_mo_75325
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Group

namespace OMA.P_mo_75325

lemma exists_min {G Q : Type} [Group G] [Group Q] (π : G →* Q) (hπ : Function.Surjective π)
    (L : G → ℕ) (q : Q) : ∃ g, π g = q ∧ ∀ g', π g' = q → L g ≤ L g' := by
  classical
  have h : ∃ n, ∃ g, π g = q ∧ L g = n := by
    obtain ⟨g, hg⟩ := hπ q
    exact ⟨_, g, hg, rfl⟩
  obtain ⟨g, hg, hn⟩ := Nat.find_spec h
  refine ⟨g, hg, fun g' hg' => ?_⟩
  rw [hn]
  exact Nat.find_min' h ⟨g', hg', rfl⟩

end OMA.P_mo_75325

/-- Choose an L-minimal lift in each fibre; all claims follow from invariance and minimality. -/
theorem OMA.solution : type_of% @OMA.S_mo_75325.main := by
  intro G Q _ _ π hπ L hL0 hLinv hLmul
  choose s hs hsmin using fun q => OMA.P_mo_75325.exists_min π hπ L q
  have hmin : ∀ g, L (s (π g)) ≤ L g := fun g => hsmin _ g rfl
  have hsym : ∀ a b, L (s (a⁻¹ * b)) ≤ L (s (b⁻¹ * a)) := by
    intro a b
    have := hmin (s (b⁻¹ * a))⁻¹
    rw [map_inv, hs, hLinv] at this
    simpa [mul_inv_rev] using this
  refine ⟨s, hs, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    constructor
    · intro a b
      constructor
      · rintro ⟨x, y, hx, hy, hxy⟩
        refine ⟨s a * x⁻¹ * y * (s b)⁻¹, ?_, ?_⟩
        · simp [hs, hx, hy]
        · have := (hR (s a * x⁻¹) (by simp [hs, hx]) x y).2 hxy
          simpa [mul_assoc] using this
      · rintro ⟨k, hk, hR'⟩
        exact ⟨s a, k * s b, hs a, by simp [hk, hs], hR'⟩
    · intro a b u v hu hv
      have := hR u⁻¹ (by simp [hu]) (u * s a) (v * s b)
      simp only [OMA.S_mo_75325.labels, Set.mem_ofPred_eq]
      rw [← this]
      simp [mul_assoc, hu, hv]
  · intro a b
    simp only [OMA.S_mo_75325.lee]
    constructor
    · intro h
      have h1 := (hL0 _).1 h
      have := hs (a⁻¹ * b)
      rw [h1, map_one] at this
      exact inv_mul_eq_one.1 this.symm
    · rintro rfl
      simp only [inv_mul_cancel]
      have := hmin 1
      rw [map_one, (hL0 1).2 rfl] at this
      omega
  · intro a b
    simp only [OMA.S_mo_75325.lee]
    exact le_antisymm (hsym a b) (hsym b a)
  · intro a b c
    simp only [OMA.S_mo_75325.lee]
    have := hmin (s (a⁻¹ * b) * s (b⁻¹ * c))
    rw [map_mul, hs, hs] at this
    have h2 := hLmul (s (a⁻¹ * b)) (s (b⁻¹ * c))
    have e : a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c := by group
    rw [e] at this
    omega
  · intro t ht htmin
    funext a b
    simp only [OMA.S_mo_75325.lee]
    apply le_antisymm
    · have := htmin (s (a⁻¹ * b))
      rwa [hs] at this
    · have := hmin (t (a⁻¹ * b))
      rwa [ht] at this
