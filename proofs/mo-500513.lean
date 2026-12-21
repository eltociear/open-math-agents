import OMAStatements.S_mo_500513
namespace OMA.P_mo_500513
open OMA.S_mo_500513 Topology

theorem nu_inj {s t : ℂ} (hs : s ≠ 1) (ht : t ≠ 1) (h : nu s = nu t) : s = t := by
  simp only [nu, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  by_cases hA : s * (s - 1) = 0
  · have hs0 : s = 0 := by
      rcases mul_eq_zero.1 hA with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hs
    have ht0 : t = 0 := by
      rw [hA] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) ht
    rw [hs0, ht0]
  · rw [← h1] at h2
    exact mul_right_cancel₀ hA h2

theorem mem_sat (Z : Set Y) (p : Ambient) : p ∈ saturation Z ↔ ∃ t ∈ Z, nu t = p.1 := by
  constructor
  · rintro ⟨t, ht, a, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, p.2 - t, Prod.ext (by simp [shift, graph, h]) (by simp [shift, graph])⟩

theorem range_nu (q : ℂ × ℂ) (hq : q ∈ Set.range nu) : ∃ t : Y, nu t = q := by
  obtain ⟨s, rfl⟩ := hq
  by_cases hs : s = 1
  · exact ⟨⟨0, zero_ne_one⟩, by simp [nu, hs]⟩
  · exact ⟨⟨s, hs⟩, rfl⟩

theorem notB (z : ℂ) (h0 : z ∈ Metric.ball (0:ℂ) (1/2)) : z ∉ Metric.ball (1:ℂ) (1/2) := by
  intro h1
  rw [Metric.mem_ball] at h0 h1
  have h := dist_triangle_left (0:ℂ) 1 z
  have : dist (0:ℂ) 1 = 1 := by simp [Complex.dist_eq]
  linarith

theorem along_any (ε ε' : ℂ) (W : Set Y) (f : Y → ℂ) : along ε W f → along ε' W f := by
  classical
  intro h t ht
  obtain ⟨U, hU, _, htU, g, ⟨hgl, _⟩, hfg⟩ := h t ht
  by_cases ht0 : (t : ℂ) = 0
  · have h0U : (0:ℂ) ∈ U := ht0 ▸ htU
    have m0 : (0:ℂ) ∈ Metric.ball (0:ℂ) (1/2) := Metric.mem_ball_self (by norm_num)
    have m1 : (1:ℂ) ∈ Metric.ball (1:ℂ) (1/2) := Metric.mem_ball_self (by norm_num)
    refine ⟨(U ∩ Metric.ball 0 (1/2)) ∪ Metric.ball 1 (1/2),
      (hU.inter Metric.isOpen_ball).union Metric.isOpen_ball,
      iff_of_true (Or.inl ⟨h0U, m0⟩) (Or.inr m1), Or.inl ⟨htU, by rw [ht0]; exact m0⟩,
      fun s => if s ∈ Metric.ball (1:ℂ) (1/2) then ε' * g 0 else g s, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rcases hs with ⟨hsU, hs0⟩ | hs1
      · filter_upwards [hgl s hsU, Metric.isOpen_ball.mem_nhds hs0] with z hz hz0
        rw [if_neg (notB z hz0), if_neg (notB s hs0)]; exact hz
      · filter_upwards [Metric.isOpen_ball.mem_nhds hs1] with z hz
        rw [if_pos hz, if_pos hs1]
    · intro _
      dsimp only; rw [if_pos m1, if_neg (notB 0 m0)]
    · have hev : ∀ᶠ s : Y in 𝓝 t, (s : ℂ) ∈ Metric.ball (0:ℂ) (1/2) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [ht0]; exact m0))
      filter_upwards [hfg, hev] with s hs hs0
      rw [if_neg (notB _ hs0)]; exact hs
  · refine ⟨U ∩ ({0, 1} : Set ℂ)ᶜ, hU.inter (Set.Finite.isClosed (by simp)).isOpen_compl,
      ?_, ⟨htU, ?_⟩, g, ⟨fun s hs => hgl s hs.1, fun h => absurd h (by simp)⟩, hfg⟩
    · simp
    · simp [ht0, t.2]

end OMA.P_mo_500513

open OMA.S_mo_500513 OMA.P_mo_500513 in
/-- nu is injective off t = 1, saturations are preimages of nu-images, locally constant
sections on ℂ are constant, and away from the node (or by regluing near 1) any ε is attainable. -/
theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a h
    have := congrArg Prod.snd h
    simpa [shift] using this
  · intro p hp
    obtain ⟨t, ht⟩ := range_nu _ hp
    refine ⟨t, ⟨p.2 - t, Prod.ext (by simp [shift, graph, ht]) (by simp [shift, graph])⟩, ?_⟩
    rintro s ⟨a, ha⟩
    apply Subtype.ext
    apply nu_inj s.2 t.2
    have := congrArg Prod.fst ha
    simp only [shift, graph] at this
    rw [this, ht]
  · intro Z hZ
    rcases hZ with hZ | rfl
    · left
      refine ⟨(fun t : Y => nu t) '' Z, hZ.image _, ?_⟩
      ext p
      rw [mem_sat]
      exact Iff.rfl
    · right
      ext p
      rw [mem_sat, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, -, h⟩
        exact ⟨t, h⟩
      · intro hp
        obtain ⟨t, ht⟩ := range_nu _ hp
        exact ⟨t, trivial, ht⟩
  · exact ⟨fun _ => 1, ⟨fun t _ => Filter.Eventually.of_forall (fun _ => rfl), fun _ => by simp⟩,
      fun h => one_ne_zero (congrFun h 0)⟩
  · rintro g ⟨hloc, h01⟩
    have hlc : IsLocallyConstant g :=
      (IsLocallyConstant.iff_eventually_eq g).2 (fun x => hloc x trivial)
    have hc : ∀ x, g x = g 0 := fun x => hlc.apply_eq_of_preconnectedSpace x 0
    have h1 := h01 trivial
    rw [hc 1] at h1
    have hg0 : g 0 = 0 := by linear_combination h1 / 2
    funext x
    rw [hc x, hg0]
    rfl
  · intro W _ f
    exact ⟨along_any 1 (-1) W f, along_any (-1) 1 W f⟩
