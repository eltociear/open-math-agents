import OMAStatements.S_mo_352462
import Mathlib

namespace OMA.P_mo_352462

open OMA.S_mo_352462

universe u v w

section alg
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

theorem fixed_smul (K : Set G) (n : G) (hn : ∀ k, k ∈ K ↔ n⁻¹ * k * n ∈ K) (x : X)
    (hx : x ∈ fixedBySet K) : n • x ∈ fixedBySet K := by
  intro k hk
  have h1 := hx _ ((hn k).1 hk)
  have h2 : k • n • x = n • ((n⁻¹ * k * n) • x) := by
    simp only [smul_smul]; congr 1; group
  rw [h2, h1]

theorem upper_smul (K : Set G) (H : Subgroup G) (n : G) (hn : ∀ k, k ∈ K ↔ n⁻¹ * k * n ∈ K)
    (x : X) (hx : x ∈ upperStratum K H) : n • x ∈ upperStratum K H := by
  obtain ⟨hf, g, hg⟩ := hx
  refine ⟨fixed_smul K n hn x hf, n * g, fun h hh => ?_⟩
  have h2 : (n * g * h * (n * g)⁻¹) • n • x = n • ((g * h * g⁻¹) • x) := by
    simp only [smul_smul]; congr 1; group
  rw [h2, hg h hh]

theorem exact_smul (K : Set G) (H : Subgroup G) (n : G) (hn : ∀ k, k ∈ K ↔ n⁻¹ * k * n ∈ K)
    (x : X) (hx : x ∈ exactStratum K H) : n • x ∈ exactStratum K H := by
  obtain ⟨hf, g, hg⟩ := hx
  refine ⟨fixed_smul K n hn x hf, n * g, fun a => ?_⟩
  have h2 : a • n • x = n • x ↔ (n⁻¹ * a * n) • x = x := by
    constructor
    · intro h
      have : (n⁻¹ * a * n) • x = n⁻¹ • (a • n • x) := by simp only [smul_smul, mul_assoc]
      rw [this, h, smul_smul]; simp
    · intro h
      have : a • n • x = n • ((n⁻¹ * a * n) • x) := by
        simp only [smul_smul]; congr 1; group
      rw [this, h]
  rw [h2, hg]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨h, hh, ?_⟩
    have : a = n * (n⁻¹ * a * n) * n⁻¹ := by group
    rw [this, e]; group
  · rintro ⟨h, hh, e⟩
    refine ⟨h, hh, ?_⟩
    rw [e]; group

theorem exact_sub_upper (K : Set G) (H : Subgroup G) (x : X) (hx : x ∈ exactStratum K H) :
    x ∈ upperStratum K H := by
  obtain ⟨hf, g, hg⟩ := hx
  exact ⟨hf, g, fun h hh => (hg _).2 ⟨h, hh, rfl⟩⟩

theorem subconj_of (K : Set G) (H H' : Subgroup G) (x : X) (hx : x ∈ exactStratum K H')
    (hu : x ∈ upperStratum K H) : subconj H H' := by
  obtain ⟨-, g', hg'⟩ := hx
  obtain ⟨-, g1, hg1⟩ := hu
  refine ⟨g'⁻¹ * g1, fun h hh => ?_⟩
  obtain ⟨h', hh', e⟩ := (hg' _).1 (hg1 h hh)
  have : g'⁻¹ * g1 * h * (g'⁻¹ * g1)⁻¹ = g'⁻¹ * (g1 * h * g1⁻¹) * g' := by group
  rw [this, e]
  have : g'⁻¹ * (g' * h' * g'⁻¹) * g' = h' := by group
  rw [this]; exact hh'

theorem exact_conj (K : Set G) (H H' : Subgroup G) (x : X) (hx : x ∈ exactStratum K H')
    (c : G) (hc : ∀ a : G, a ∈ H ↔ c * a * c⁻¹ ∈ H') : x ∈ exactStratum K H := by
  obtain ⟨hf, g', hg'⟩ := hx
  refine ⟨hf, g' * c, fun a => ?_⟩
  rw [hg']
  constructor
  · rintro ⟨h', hh', e⟩
    refine ⟨c⁻¹ * h' * c, ?_, ?_⟩
    · rw [hc]
      have : c * (c⁻¹ * h' * c) * c⁻¹ = h' := by group
      rw [this]; exact hh'
    · rw [e]; group
  · rintro ⟨h, hh, e⟩
    refine ⟨c * h * c⁻¹, (hc h).1 hh, ?_⟩
    rw [e]; group

end alg

section top
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

theorem stab_closed (x : X) : IsClosed {g : G | g • x = x} :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem closed_of_exact (K : Set G) (H : Subgroup G) (x : X) (hx : x ∈ exactStratum K H) :
    IsClosed (H : Set G) := by
  obtain ⟨-, g, hg⟩ := hx
  have : (H : Set G) = (fun h : G => g * h * g⁻¹) ⁻¹' {a : G | a • x = x} := by
    ext h
    simp only [SetLike.mem_coe, Set.mem_preimage]
    constructor
    · intro hh; exact (hg _).2 ⟨h, hh, rfl⟩
    · intro hh
      obtain ⟨h', hh', e⟩ := (hg _).1 hh
      have : h = h' := by
        have := congrArg (fun t => g⁻¹ * t * g) e
        simpa [mul_assoc] using this
      rw [this]; exact hh'
  rw [this]
  exact (stab_closed x).preimage (by fun_prop)

theorem fixed_closed (K : Set G) : IsClosed (fixedBySet K : Set X) := by
  have : (fixedBySet K : Set X) = ⋂ k ∈ K, {x : X | k • x = x} := by
    ext x; simp [fixedBySet]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (continuous_const_smul k) continuous_id

theorem fixed_closure (K : Set G) : fixedBySet (closure K) = (fixedBySet K : Set X) := by
  ext x
  constructor
  · intro hx k hk; exact hx k (subset_closure hk)
  · intro hx k hk
    have : closure K ⊆ {g : G | g • x = x} := closure_minimal (fun k hk => hx k hk) (stab_closed x)
    exact this hk

theorem upper_closed [CompactSpace G] (K : Set G) (H : Subgroup G) :
    IsClosed (upperStratum (X := X) K H) := by
  have hT : IsClosed {p : G × X | ∀ h ∈ H, (p.1 * h * p.1⁻¹) • p.2 = p.2} := by
    have : {p : G × X | ∀ h ∈ H, (p.1 * h * p.1⁻¹) • p.2 = p.2} =
        ⋂ h ∈ H, {p : G × X | (p.1 * h * p.1⁻¹) • p.2 = p.2} := by
      ext p; simp
    rw [this]
    exact isClosed_biInter fun h _ => isClosed_eq (by fun_prop) continuous_snd
  have h2 : upperStratum (X := X) K H = fixedBySet K ∩
      Prod.snd '' {p : G × X | ∀ h ∈ H, (p.1 * h * p.1⁻¹) • p.2 = p.2} := by
    ext x
    constructor
    · rintro ⟨hf, g, hg⟩
      exact ⟨hf, ⟨(g, x), hg, rfl⟩⟩
    · rintro ⟨hf, ⟨⟨g, y⟩, hg, rfl⟩⟩
      exact ⟨hf, g, hg⟩
  rw [h2]
  exact (fixed_closed K).inter (isClosedMap_snd_of_compactSpace _ hT)

theorem part3 {Q : Type w} [CompactSpace G] [TopologicalSpace Q]
    (K : Set G) (O : Finset (Subgroup G))
    (hO : ∀ x ∈ (fixedBySet K : Set X), ∃ H' ∈ O, x ∈ exactStratum K H')
    (hanti : ∀ H₁ H₂ : Subgroup G, IsClosed (H₁ : Set G) → IsClosed (H₂ : Set G) →
      subconj H₁ H₂ → subconj H₂ H₁ → ∃ g : G, ∀ a : G, a ∈ H₁ ↔ g * a * g⁻¹ ∈ H₂)
    (π : X → Q) (hπ_closed : IsClosedMap π)
    (hπ_eq : ∀ x y : X, π x = π y ↔ ∃ n : G, (∀ k, k ∈ K ↔ n⁻¹ * k * n ∈ K) ∧ n • x = y)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (Y : Set X)
    (hY : Y = ⋃ H' ∈ O, ⋃ (_ : subconj H H' ∧ ¬ subconj H' H), upperStratum K H') :
    IsClosed (upperStratum (X := X) K H) ∧
    IsClosed Y ∧
    upperStratum K H \ Y = exactStratum K H ∧
    IsClosed (π '' upperStratum K H) ∧
    IsClosed (π '' Y) ∧
    (π '' upperStratum K H) \ (π '' Y) = π '' exactStratum K H := by
  have hYmem : ∀ x, x ∈ Y ↔ ∃ H' ∈ O, (subconj H H' ∧ ¬ subconj H' H) ∧ x ∈ upperStratum K H' := by
    intro x; rw [hY]; simp only [Set.mem_iUnion, exists_prop]
  have hU := upper_closed (X := X) K H
  have hYc : IsClosed Y := by
    rw [hY]
    refine isClosed_biUnion_finset fun H' _ => ?_
    by_cases hp : subconj H H' ∧ ¬ subconj H' H
    · simpa [hp] using upper_closed (X := X) K H'
    · simp [hp]
  have hE : upperStratum K H \ Y = exactStratum (X := X) K H := by
    ext x
    constructor
    · rintro ⟨hu, hnY⟩
      obtain ⟨H', hH'O, hx'⟩ := hO x hu.1
      have s1 := subconj_of K H H' x hx' hu
      have s2 : subconj H' H := by
        by_contra hcon
        exact hnY ((hYmem x).2 ⟨H', hH'O, ⟨s1, hcon⟩, exact_sub_upper K H' x hx'⟩)
      obtain ⟨c, hc⟩ := hanti H H' hH (closed_of_exact K H' x hx') s1 s2
      exact exact_conj K H H' x hx' c hc
    · intro hx
      refine ⟨exact_sub_upper K H x hx, fun hxY => ?_⟩
      obtain ⟨H', -, ⟨-, hn⟩, hu'⟩ := (hYmem x).1 hxY
      exact hn (subconj_of K H' H x hx hu')
  have hsat : ∀ x y : X, π x = π y → x ∈ Y → y ∈ Y := by
    intro x y hxy hxY
    obtain ⟨n, hn, rfl⟩ := (hπ_eq x y).1 hxy
    obtain ⟨H', hH'O, hp, hu'⟩ := (hYmem x).1 hxY
    exact (hYmem _).2 ⟨H', hH'O, hp, upper_smul K H' n hn x hu'⟩
  refine ⟨hU, hYc, hE, hπ_closed _ hU, hπ_closed _ hYc, ?_⟩
  rw [← hE]
  ext q
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hq⟩
    exact ⟨u, ⟨hu, fun huY => hq ⟨u, huY, rfl⟩⟩, rfl⟩
  · rintro ⟨e, ⟨heU, heY⟩, rfl⟩
    refine ⟨⟨e, heU, rfl⟩, ?_⟩
    rintro ⟨y, hyY, hye⟩
    exact heY (hsat y e hye hyY)

end top

theorem part4 {Q : Type u} [TopologicalSpace Q] (χc : Set Q → ℤ) (h0 : χc ∅ = 0)
    (hadd : ∀ A B : Set Q, IsClosed A → IsClosed B → B ⊆ A → χc A = χc (A \ B) + χc B) :
    ∀ (m : ℕ) (F : Fin (m + 1) → Set Q), (∀ i, IsClosed (F i)) → F 0 = ∅ → Monotone F →
      χc (F (Fin.last m)) = ∑ i : Fin m, χc (F i.succ \ F i.castSucc) := by
  intro m
  induction m with
  | zero =>
    intro F _ hF0 _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have : Fin.last 0 = 0 := rfl
    rw [this, hF0, h0]
  | succ m ih =>
    intro F hc hF0 hmono
    have ih' := ih (fun i => F i.castSucc) (fun i => hc _) (by simpa using hF0)
      (fun a b hab => hmono (by simpa using hab))
    rw [Fin.sum_univ_castSucc]
    have h1 := hadd (F (Fin.last (m + 1))) (F (Fin.last m).castSucc) (hc _) (hc _)
      (hmono (Fin.le_last _))
    rw [h1, ih']
    simp only [Fin.succ_last, Fin.succ_castSucc]
    ring

end OMA.P_mo_352462

open OMA.S_mo_352462 OMA.P_mo_352462 in
/-- Stabilizers are closed preimages; upper strata are projections of closed sets along compact G; exact strata are separated via antisymmetry; telescoping by induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ K H
    refine ⟨stab_closed, ?_, fixed_closed K, fixed_closure K⟩
    intro hH
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
    exact hH (closed_of_exact K H x hx)
  · intro G X _ _ K H n hn
    exact ⟨fixed_smul K n hn, upper_smul K H n hn, exact_smul K H n hn⟩
  · intro G X Q _ _ _ _ _ _ _ _ _ K O hO hanti π hπ_closed hπ_eq H hH
    exact part3 K O hO hanti π hπ_closed hπ_eq H hH _ rfl
  · intro Q _ χc h0 hadd m F hc hF0 hmono
    exact part4 χc h0 hadd m F hc hF0 hmono
