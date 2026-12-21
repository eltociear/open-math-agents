import OMAStatements.S_mo_339717
namespace OMA.P_mo_339717
open OMA.S_mo_339717

theorem hsucc (q : ℕ → ℚ) (k : ℕ) : height q (k + 1) = height q k + q k := by
  simp [height, Finset.sum_range_succ]

theorem comb (n : ℕ) (p q : ℕ → ℚ) (hn : height p n = height q n)
    (hpm : ∀ i, i + 1 < n → p (i + 1) ≤ p i) (hqm : ∀ i, i + 1 < n → q (i + 1) ≤ q i)
    (hdrop : ∀ i, i + 1 < n → q (i + 1) < q i → height q (i + 1) ≤ height p (i + 1)) :
    ∀ k ≤ n, height q k ≤ height p k := by
  have nd : ∀ i, i + 1 < n → height p (i + 1) < height q (i + 1) → q (i + 1) = q i := by
    intro i hi hf
    rcases (hqm i hi).lt_or_eq with h | h
    · exact absurd (hdrop i hi h) (not_le.mpr hf)
    · exact h
  have fwd : ∀ m j, j + m = n → height p j < height q j → (j < n → p j - q j ≤ 0) → False := by
    intro m
    induction m with
    | zero => intro j hj hf _; simp at hj; subst hj; linarith
    | succ m ih =>
      intro j hj hf hg
      have hg' := hg (by omega)
      have hf1 : height p (j + 1) < height q (j + 1) := by
        rw [hsucc, hsucc]; linarith
      refine ih (j + 1) (by omega) hf1 (fun hj1 => ?_)
      have := nd j hj1 hf1
      have := hpm j hj1
      linarith
  have bwd : ∀ j, j < n → height p j < height q j → 0 < p j - q j → False := by
    intro j
    induction j with
    | zero => intro _ hf _; simp [height] at hf
    | succ j ih =>
      intro hj hf hg
      have h1 := nd j hj hf
      have h2 := hpm j hj
      rw [hsucc, hsucc] at hf
      exact ih (by omega) (by linarith) (by linarith)
  intro k hk
  by_contra hf
  push_neg at hf
  have hkn : k < n := by
    rcases hk.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  rcases le_or_gt (p k - q k) 0 with hg | hg
  · exact fwd (n - k) k (by omega) hf (fun _ => hg)
  · exact bwd k hkn hf hg

end OMA.P_mo_339717

/-- Closed maps have closed ranges, so a point in the closure of the q-stratum lies in every range forced by a drop of q, giving height q ≤ height p at drops; concavity of heights between drops then gives it everywhere. -/
theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hcl n D p q ⟨x, hxp, hxq⟩
  obtain ⟨hpD, hpm, hp3, _⟩ := hxp
  have hne : (OMA.S_mo_339717.stratum forget n D q).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hxq
    exact hxq
  obtain ⟨y, hqD, hqm, _, _⟩ := hne
  have hdrop : ∀ i, i + 1 < n → q (i + 1) < q i →
      OMA.S_mo_339717.height q (i + 1) ≤ OMA.S_mo_339717.height p (i + 1) := by
    intro i hi hlt
    have hsub : OMA.S_mo_339717.stratum forget n D q ⊆
        Set.range (forget (i + 1) (OMA.S_mo_339717.height q (i + 1))) :=
      fun z hz => hz.2.2.2 i hi hlt
    have hc := (hcl (i + 1) (OMA.S_mo_339717.height q (i + 1))).isClosed_range
    exact hp3 (i + 1) (by omega) _ (closure_minimal hsub hc hxq)
  have heq : OMA.S_mo_339717.height p n = OMA.S_mo_339717.height q n := by rw [hpD, hqD]
  have c := OMA.P_mo_339717.comb n p q heq hpm hqm hdrop
  exact ⟨heq, fun k hk => ⟨c k hk, by linarith [c k hk]⟩⟩
