import OMAStatements.S_lefschetz_standard_conjecture
/- Build degree projectors from the inverses by downward induction (π_m = L^m R Z_m R, π_{-m} = Z_m R L^m R),
then Λ = Σ_j G_j π_j with G_j = L^{j-1} Z_j or Z_{2-j} L^{1-j}; conversely Z_n = Λ^n. -/

namespace OMA.P_lsc
open OMA.S_lefschetz_standard_conjecture

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (X : LefschetzData K V)

lemma pow_mem {a : ℤ} {f : Module.End K V} (hf : f ∈ X.C a) (n : ℕ) : f ^ n ∈ X.C (n * a) := by
  induction n with
  | zero => simpa using X.diagonal
  | succ n ih =>
    rw [pow_succ]
    have h := X.compose ih hf
    have e : ((n + 1 : ℕ) : ℤ) * a = n * a + a := by push_cast; ring
    rw [e]; exact h

lemma Lpow_C (n : ℕ) : X.L ^ n ∈ X.C n := by simpa using pow_mem X X.hyperplane n

lemma Lpow_H {j : ℤ} {x : V} (hx : x ∈ X.H j) (r : ℕ) : (X.L ^ r) x ∈ X.H (j + 2 * r) :=
  X.shift (Lpow_C X r) j x hx

lemma Lpow_add (a b : ℕ) (x : V) : (X.L ^ a) ((X.L ^ b) x) = (X.L ^ (a + b)) x := by
  rw [pow_add]; rfl

lemma H_zero (hS : X.Spanned) {k : ℤ} (hk : (X.d : ℤ) < k ∨ k < -(X.d : ℤ)) {y : V}
    (hy : y ∈ X.H k) : y = 0 := by
  have h := hS k hy
  have : {y | ∃ s ≤ X.d, ∃ r ≤ s, 2 * (r : ℤ) - s = k ∧ ∃ x, X.Primitive s x ∧ (X.L ^ r) x = y}
      = (∅ : Set V) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, r, hr, e, -⟩
    omega
  rw [this, Submodule.span_empty] at h
  simpa using h

def IsRange (m : ℕ) (R : Module.End K V) : Prop :=
  ∀ k : ℤ, ∀ y ∈ X.H k, R y = if -(m : ℤ) ≤ k ∧ k ≤ m then y else 0

def IsProj (j : ℤ) (π : Module.End K V) : Prop :=
  ∀ k : ℤ, ∀ y ∈ X.H k, π y = if k = j then y else 0

lemma step (hI : X.Inverses) (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ X.d) (R : Module.End K V)
    (hR : R ∈ X.C 0) (hRr : IsRange X m R) :
    (∃ π ∈ X.C 0, IsProj X m π) ∧ (∃ π ∈ X.C 0, IsProj X (-(m : ℤ)) π) ∧
      (∃ R' ∈ X.C 0, IsRange X (m - 1) R') := by
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := hI m hmd
  have hZs : ∀ k y, y ∈ X.H k → Z y ∈ X.H (k - 2 * m) := fun k y hy => by
    have := X.shift hZ k y hy
    convert this using 2; ring
  have hLs : ∀ k y, y ∈ X.H k → (X.L ^ m) y ∈ X.H (k + 2 * m) := fun k y hy => Lpow_H X hy m
  have hp : ∀ k y, y ∈ X.H k → (X.L ^ m * R * Z * R) y = if k = m then y else 0 := by
    intro k y hy
    simp only [Module.End.mul_apply]
    rw [hRr k y hy]
    by_cases hk : -(m : ℤ) ≤ k ∧ k ≤ m
    · rw [if_pos hk, hRr _ _ (hZs k y hy)]
      by_cases hkm : k = m
      · subst hkm
        rw [if_pos (by omega), if_pos rfl, hZ2 y hy]
      · rw [if_neg (by omega), if_neg hkm, map_zero]
    · rw [if_neg hk, map_zero, map_zero, map_zero, if_neg (by omega)]
  have hn : ∀ k y, y ∈ X.H k → (Z * R * X.L ^ m * R) y = if k = -(m : ℤ) then y else 0 := by
    intro k y hy
    simp only [Module.End.mul_apply]
    rw [hRr k y hy]
    by_cases hk : -(m : ℤ) ≤ k ∧ k ≤ m
    · rw [if_pos hk, hRr _ _ (hLs k y hy)]
      by_cases hkm : k = -(m : ℤ)
      · subst hkm
        rw [if_pos (by omega), if_pos rfl, hZ1 y hy]
      · rw [if_neg (by omega), if_neg hkm, map_zero]
    · rw [if_neg hk, map_zero, map_zero, map_zero, if_neg (by omega)]
  have hpC : X.L ^ m * R * Z * R ∈ X.C 0 := by
    have := X.compose (X.compose (X.compose (Lpow_C X m) hR) hZ) hR
    convert this using 2; ring
  have hnC : Z * R * X.L ^ m * R ∈ X.C 0 := by
    have := X.compose (X.compose (X.compose hZ hR) (Lpow_C X m)) hR
    convert this using 2; ring
  refine ⟨⟨_, hpC, hp⟩, ⟨_, hnC, hn⟩, ⟨R - X.L ^ m * R * Z * R - Z * R * X.L ^ m * R,
    sub_mem (sub_mem hR hpC) hnC, ?_⟩⟩
  intro k y hy
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hRr k y hy, hp k y hy, hn k y hy]
  split_ifs <;> (try simp) <;> omega

lemma range_all (hS : X.Spanned) (hI : X.Inverses) :
    ∀ t ≤ X.d, ∃ R ∈ X.C 0, IsRange X (X.d - t) R := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1, X.diagonal, fun k y hy => ?_⟩
    rw [Module.End.one_apply]
    split_ifs with h
    · rfl
    · exact H_zero X hS (by omega) hy
  | succ t ih =>
    intro ht
    obtain ⟨R, hR, hRr⟩ := ih (by omega)
    obtain ⟨-, -, R', hR', hR'r⟩ := step X hI (X.d - t) (by omega) (by omega) R hR hRr
    refine ⟨R', hR', ?_⟩
    rw [show X.d - (t + 1) = X.d - t - 1 by omega]
    exact hR'r

lemma exists_proj (hS : X.Spanned) (hI : X.Inverses) (j : ℤ) :
    ∃ π ∈ X.C 0, IsProj X j π := by
  by_cases h : (X.d : ℤ) < j ∨ j < -(X.d : ℤ)
  · refine ⟨0, zero_mem _, fun k y hy => ?_⟩
    split_ifs with hk
    · subst hk; rw [H_zero X hS h hy]; rfl
    · rfl
  by_cases h0 : j = 0
  · obtain ⟨R, hR, hRr⟩ := range_all X hS hI X.d le_rfl
    refine ⟨R, hR, fun k y hy => ?_⟩
    rw [hRr k y hy]
    split_ifs <;> first | rfl | omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j = m ∨ j = -(m : ℤ) := ⟨j.natAbs, by omega⟩
  obtain ⟨R, hR, hRr⟩ := range_all X hS hI (X.d - m) (by omega)
  rw [show X.d - (X.d - m) = m by omega] at hRr
  obtain ⟨h1, h2, -⟩ := step X hI m (by omega) (by omega) R hR hRr
  rcases hm with rfl | rfl
  · exact h1
  · exact h2

lemma exists_G (hI : X.Inverses) (j : ℤ) :
    ∃ G ∈ X.C (-1), ∀ s ≤ X.d, ∀ x, X.Primitive s x →
      (-(s : ℤ) = j → G x = 0) ∧
      ∀ r < s, 2 * ((r : ℤ) + 1) - s = j → G ((X.L ^ (r + 1)) x) = (X.L ^ r) x := by
  rcases le_or_gt j 0 with hj | hj
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨j.natAbs, by omega⟩
    by_cases hm : m + 2 ≤ X.d
    · obtain ⟨Z, hZ, hZ1, -⟩ := hI (m + 2) hm
      refine ⟨Z * X.L ^ (m + 1), ?_, ?_⟩
      · have := X.compose hZ (Lpow_C X (m + 1))
        convert this using 2; push_cast; ring
      intro s hs x hx
      constructor
      · intro e
        have : s = m := by omega
        subst this
        rw [Module.End.mul_apply, hx.2, map_zero]
      · intro r hr e
        have hw := Lpow_H X hx.1 r
        rw [show -(s : ℤ) + 2 * (r : ℤ) = -((m + 2 : ℕ) : ℤ) by push_cast; omega] at hw
        rw [Module.End.mul_apply, Lpow_add, show m + 1 + (r + 1) = m + 2 + r by omega,
          ← Lpow_add, hZ1 _ hw]
    · refine ⟨0, zero_mem _, fun s hs x hx => ⟨fun _ => rfl, fun r hr e => ?_⟩⟩
      omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨j.natAbs - 1, by omega⟩
    by_cases hn : n + 1 ≤ X.d
    · obtain ⟨Z, hZ, hZ1, -⟩ := hI (n + 1) hn
      refine ⟨X.L ^ n * Z, ?_, ?_⟩
      · have := X.compose (Lpow_C X n) hZ
        convert this using 2; push_cast; ring
      intro s hs x hx
      constructor
      · intro e; omega
      · intro r hr e
        have hw := Lpow_H X hx.1 (r - n)
        rw [show -(s : ℤ) + 2 * ((r - n : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) by omega] at hw
        have hL : (X.L ^ (r + 1)) x = (X.L ^ (n + 1)) ((X.L ^ (r - n)) x) := by
          rw [Lpow_add, show n + 1 + (r - n) = r + 1 by omega]
        rw [Module.End.mul_apply, hL, hZ1 _ hw, Lpow_add, show n + (r - n) = r by omega]
    · refine ⟨0, zero_mem _, fun s hs x hx => ⟨fun e => by omega, fun r hr e => ?_⟩⟩
      omega

lemma inv_to_low (hS : X.Spanned) (hI : X.Inverses) : X.Lowering := by
  choose π hπC hπ using exists_proj X hS hI
  choose G hGC hG using exists_G X hI
  refine ⟨∑ j ∈ Finset.Icc (-(X.d : ℤ)) X.d, G j * π j, ?_, ?_⟩
  · refine AddSubgroup.sum_mem _ (fun j _ => ?_)
    have := X.compose (hGC j) (hπC j)
    simpa using this
  have key : ∀ k : ℤ, -(X.d : ℤ) ≤ k → k ≤ X.d → ∀ y ∈ X.H k,
      (∑ j ∈ Finset.Icc (-(X.d : ℤ)) X.d, G j * π j) y = G k y := by
    intro k hk1 hk2 y hy
    rw [LinearMap.sum_apply, Finset.sum_eq_single k]
    · rw [Module.End.mul_apply, hπ k k y hy, if_pos rfl]
    · intro b _ hb
      rw [Module.End.mul_apply, hπ b k y hy, if_neg (fun h => hb h.symm), map_zero]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) h
  intro s hs x hx
  constructor
  · rw [key (-(s : ℤ)) (by omega) (by omega) x hx.1]
    exact (hG (-(s : ℤ)) s hs x hx).1 rfl
  · intro r hr
    have hmem := Lpow_H X hx.1 (r + 1)
    rw [key _ (by omega) (by omega) _ hmem]
    exact (hG _ s hs x hx).2 r hr (by push_cast; ring)

lemma low_to_inv (hS : X.Spanned) (hL : X.Lowering) : X.Inverses := by
  obtain ⟨Λ, hΛC, hΛ⟩ := hL
  have hpow : ∀ s ≤ X.d, ∀ x, X.Primitive s x → ∀ t r, r + t ≤ s →
      (Λ ^ t) ((X.L ^ (r + t)) x) = (X.L ^ r) x := by
    intro s hs x hx t
    induction t with
    | zero => intro r _; simp
    | succ t ih =>
      intro r hr
      rw [pow_succ, Module.End.mul_apply, show r + (t + 1) = (r + t) + 1 by omega,
        (hΛ s hs x hx).2 (r + t) (by omega), ih r (by omega)]
  intro n hn
  refine ⟨Λ ^ n, by simpa using pow_mem X hΛC n, ?_, ?_⟩
  · intro x hx
    have hle : X.H (-(n : ℤ)) ≤ LinearMap.ker (Λ ^ n * X.L ^ n - 1) := by
      refine (hS _).trans (Submodule.span_le.mpr ?_)
      rintro y ⟨s, hs, r, hr, e, x', hx', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero, Module.End.mul_apply, Lpow_add, show n + r = r + n by omega,
        hpow s hs x' hx' n r (by omega)]
    have h2 := LinearMap.mem_ker.mp (hle hx)
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h2
    exact h2
  · intro y hy
    have hle : X.H (n : ℤ) ≤ LinearMap.ker (X.L ^ n * Λ ^ n - 1) := by
      refine (hS _).trans (Submodule.span_le.mpr ?_)
      rintro y ⟨s, hs, r, hr, e, x', hx', rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q, r = q + n := ⟨r - n, by omega⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero, Module.End.mul_apply, hpow s hs x' hx' n q (by omega), Lpow_add, add_comm]
    have h2 := LinearMap.mem_ker.mp (hle hy)
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h2
    exact h2

end OMA.P_lsc

theorem OMA.solution : type_of% @OMA.S_lefschetz_standard_conjecture.main := by
  intro K V _ _ _ X hS
  exact ⟨⟨OMA.P_lsc.inv_to_low X hS, OMA.P_lsc.low_to_inv X hS⟩,
    fun hI j => OMA.P_lsc.exists_proj X hS hI j⟩
