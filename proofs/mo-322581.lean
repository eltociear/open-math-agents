import OMAStatements.S_mo_322581
import Mathlib.Tactic

namespace OMA.S_mo_322581.Aux
open OMA.S_mo_322581

def gx (x : Nat) (p : Int × List Nat) : Int × List Nat := (-p.1, x :: p.2)
def gpx (x : Nat) (p : Int × List Nat) : Int × List Nat := (p.1, x :: p.2)
def ex (x : Nat) (p : Int × List Nat) : Int × List Nat := (p.1, mergeAt 0 (x :: p.2))

@[simp] theorem cc_nil (β : List Nat) : chainCoeff [] β = 0 := rfl
@[simp] theorem cc_cons (k : Int) (α : List Nat) (c : CompChain) (β : List Nat) :
    chainCoeff ((k, α) :: c) β = (if α = β then k else 0) + chainCoeff c β := rfl

@[simp] theorem cc_append (c1 c2 : CompChain) (β : List Nat) :
    chainCoeff (c1 ++ c2) β = chainCoeff c1 β + chainCoeff c2 β := by
  induction c1 with
  | nil => simp
  | cons p c ih => obtain ⟨k, α⟩ := p; simp [ih]; ring

@[simp] theorem cc_scale (s : Int) (c : CompChain) (β : List Nat) :
    chainCoeff (chainScale s c) β = s * chainCoeff c β := by
  induction c with
  | nil => simp [chainScale]
  | cons p c ih =>
    obtain ⟨k, α⟩ := p
    have : chainScale s ((k, α) :: c) = (s * k, α) :: chainScale s c := rfl
    rw [this, cc_cons, cc_cons, ih]; split_ifs <;> ring

theorem cc_map_gx (x : Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (c.map (gx x)) β = -chainCoeff (c.map (gpx x)) β := by
  induction c with
  | nil => simp
  | cons p c ih => obtain ⟨k, α⟩ := p; simp [gx, gpx, ih]; split_ifs <;> ring

theorem cc_map_gpx_nil (x : Nat) (c : CompChain) : chainCoeff (c.map (gpx x)) [] = 0 := by
  induction c with
  | nil => simp
  | cons p c ih => obtain ⟨k, α⟩ := p; simp [gpx, ih]

theorem cc_map_gpx_cons (x y : Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (c.map (gpx x)) (y :: β) = if x = y then chainCoeff c β else 0 := by
  induction c with
  | nil => simp
  | cons p c ih =>
    obtain ⟨k, α⟩ := p
    simp only [List.map_cons, gpx, cc_cons, List.cons.injEq] at ih ⊢
    rw [ih]; split_ifs <;> simp_all

theorem cc_map_gpx_zero (x : Nat) (c : CompChain) (h : ∀ β, chainCoeff c β = 0) (β : List Nat) :
    chainCoeff (c.map (gpx x)) β = 0 := by
  cases β with
  | nil => exact cc_map_gpx_nil x c
  | cons y β => rw [cc_map_gpx_cons, h]; simp

@[simp] theorem barDiff_nil : barDiff [] = [] := rfl
@[simp] theorem barDiff_cons (k : Int) (α : List Nat) (c : CompChain) :
    barDiff ((k, α) :: c) = chainScale k (barDiffSingle α) ++ barDiff c := rfl
@[simp] theorem barHom_nil : barHomotopy [] = [] := rfl
@[simp] theorem barHom_cons (k : Int) (α : List Nat) (c : CompChain) :
    barHomotopy ((k, α) :: c) = chainScale k (barHomotopySingle α) ++ barHomotopy c := rfl

theorem mergeAt_succ (n x : Nat) (l : List Nat) : mergeAt (n + 1) (x :: l) = x :: mergeAt n l := by
  cases l with
  | nil => cases n <;> rfl
  | cons y l => rfl

theorem mergeAt_ne_nil (k y : Nat) (l : List Nat) : mergeAt k (y :: l) ≠ [] := by
  cases l with
  | nil => cases k <;> simp [mergeAt]
  | cons z l => cases k <;> simp [mergeAt]

theorem altSign_succ (n : Nat) : altSign (n + 2) = -altSign (n + 1) := by
  unfold altSign; split_ifs <;> omega

theorem aux_cons (x : Nat) (l : List Nat) (n : Nat) :
    barDiffAux (x :: l) (n + 1) = (-1, mergeAt 0 (x :: l)) :: (barDiffAux l n).map (gx x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [barDiffAux, ih, barDiffAux, List.map_append, altSign_succ, mergeAt_succ]
    rfl

theorem dS_cons (x y : Nat) (l : List Nat) :
    barDiffSingle (x :: y :: l) = (-1, (x + y) :: l) :: (barDiffSingle (y :: l)).map (gx x) := by
  unfold barDiffSingle
  simp only [List.length_cons, Nat.add_sub_cancel]
  rw [aux_cons]; rfl

theorem dS_single (x : Nat) : barDiffSingle [x] = [] := rfl
theorem dS_nil : barDiffSingle [] = [] := rfl

theorem mem_aux (α : List Nat) (n : Nat) (p : Int × List Nat) (hp : p ∈ barDiffAux α n) :
    ∃ k, p.2 = mergeAt k α := by
  induction n with
  | zero => simp [barDiffAux] at hp
  | succ n ih =>
    rw [barDiffAux, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih hp
    · simp at hp; exact ⟨n, by rw [hp]⟩

theorem dS_ne_nil (y : Nat) (l : List Nat) (p : Int × List Nat)
    (hp : p ∈ barDiffSingle (y :: l)) : p.2 ≠ [] := by
  obtain ⟨k, hk⟩ := mem_aux _ _ p hp
  rw [hk]; exact mergeAt_ne_nil _ _ _

theorem map_gpx_scale (x : Nat) (s : Int) (c : CompChain) :
    (chainScale s c).map (gpx x) = chainScale s (c.map (gpx x)) := by
  unfold chainScale; simp only [List.map_map]; rfl

theorem barDiff_append (c1 c2 : CompChain) : barDiff (c1 ++ c2) = barDiff c1 ++ barDiff c2 := by
  induction c1 with
  | nil => rfl
  | cons p c ih => obtain ⟨k, α⟩ := p; simp [ih]

theorem Dcons (x : Nat) (c : CompChain) (hc : ∀ p ∈ c, p.2 ≠ []) (β : List Nat) :
    chainCoeff (barDiff (c.map (gx x))) β =
      chainCoeff (c.map (ex x)) β + chainCoeff ((barDiff c).map (gpx x)) β := by
  induction c with
  | nil => simp
  | cons p c ih =>
    obtain ⟨s, γ⟩ := p
    have ih' := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    have hγ : γ ≠ [] := hc (s, γ) (List.mem_cons_self ..)
    obtain ⟨γ0, γ', rfl⟩ := List.exists_cons_of_ne_nil hγ
    simp only [List.map_cons, gx, barDiff_cons, cc_append, cc_scale, List.map_append, ex] at ih' ⊢
    rw [ih', dS_cons, map_gpx_scale, cc_scale, cc_cons, cc_cons, cc_map_gx]
    simp only [mergeAt]
    by_cases h : (x + γ0) :: γ' = β <;> simp only [h, if_true, if_false] <;> ring

theorem dsq (α : List Nat) (β : List Nat) : chainCoeff (barDiff (barDiffSingle α)) β = 0 := by
  induction α generalizing β with
  | nil => rfl
  | cons x t ih =>
    rcases t with _ | ⟨y, l⟩
    · rfl
    · rw [dS_cons, barDiff_cons, cc_append, cc_scale,
        Dcons x _ (fun p hp => dS_ne_nil y l p hp), cc_map_gpx_zero x _ ih]
      rcases l with _ | ⟨z, l'⟩
      · simp [dS_single]
      · rw [dS_cons, dS_cons, List.map_cons, List.map_map]
        have hfun : (ex x ∘ gx y) = gx (x + y) := by
          funext p; simp [ex, gx, mergeAt]
        rw [hfun]
        simp only [ex, mergeAt, cc_cons, Nat.add_assoc]
        ring

theorem hom_map_ge2 (a : Nat) (ha : 2 ≤ a) (c : CompChain) :
    barHomotopy (c.map (gx a)) = c.map (fun p => (p.1, 1 :: (a - 1) :: p.2)) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨s, γ⟩ := p
    simp only [List.map_cons, gx, barHom_cons, ih]
    simp [barHomotopySingle, ha, chainScale]

theorem hom_map_one (c : CompChain) : barHomotopy (c.map (gx 1)) = [] := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨s, γ⟩ := p
    simp only [List.map_cons, gx, barHom_cons, ih]
    simp [barHomotopySingle, chainScale]

theorem cc_neg_comp (f : Int × List Nat → Int × List Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (List.map ((fun p : Int × List Nat => (-p.1, p.2)) ∘ f) c) β =
      -chainCoeff (List.map f c) β := by
  induction c with
  | nil => simp
  | cons p c ih =>
    simp only [List.map_cons, Function.comp_apply]
    rw [show f p = ((f p).1, (f p).2) from rfl, cc_cons, cc_cons, ih]
    split_ifs <;> ring

theorem listSum_cons (x : Nat) (l : List Nat) : listSum (x :: l) = x + listSum l := rfl

end OMA.S_mo_322581.Aux

open OMA.S_mo_322581 OMA.S_mo_322581.Aux in
/-- The homotopy and d² = 0 identities follow from the structural recursion
d(x::y::l) = -[(x+y)::l] - x::d(y::l); the filtration statements by downward induction
(finite case) and by choosing a large enough stage (exhaustive case). -/
theorem OMA.solution : type_of% @OMA.S_mo_322581.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn
    simp [grDeconcatCoeff, deconcatCoeff]
    omega
  · intro α
    constructor
    · rintro ⟨hpos, hsum⟩
      rcases α with _ | ⟨x, l⟩
      · simp [listSum] at hsum
      · rw [listSum_cons] at hsum
        have hx := hpos x (List.mem_cons_self ..)
        rcases l with _ | ⟨y, l'⟩
        · simp [listSum] at hsum; simp [hsum]
        · have hy := hpos y (by simp)
          rw [listSum_cons] at hsum; omega
    · rintro rfl; exact ⟨by simp, rfl⟩
  · intro m hm α ⟨hpos, hsum⟩ β
    rcases α with _ | ⟨a, rest⟩
    · simp [listSum] at hsum; omega
    · have ha := hpos a (List.mem_cons_self ..)
      by_cases ha2 : 2 ≤ a
      · have hhs : barHomotopySingle (a :: rest) = [(-1, 1 :: (a - 1) :: rest)] := by
          simp [barHomotopySingle, ha2]
        rw [hhs]
        rcases rest with _ | ⟨r, rest'⟩
        · rw [dS_single, barDiff_cons, barDiff_nil, dS_cons, dS_single]
          simp [chainScale, show 1 + (a - 1) = a by omega]
        · rw [barDiff_cons, barDiff_nil, dS_cons, dS_cons, dS_cons, List.map_cons,
            barHom_cons, hom_map_ge2 a ha2, List.map_map]
          have hfun : (gx 1 ∘ gx (a - 1)) = fun p => (p.1, 1 :: (a - 1) :: p.2) := by
            funext p; simp [gx]
          rw [hfun]
          have h1 : 1 + (a - 1) = a := by omega
          have h2 : a - 1 + r = a + r - 1 := by omega
          simp [barHomotopySingle, show 2 ≤ a + r by omega, chainScale, gx, h1, h2]
          split_ifs <;> simp only [cc_neg_comp] <;> ring
      · have ha1 : a = 1 := by omega
        subst ha1
        rcases rest with _ | ⟨r, rest'⟩
        · simp [listSum] at hsum; omega
        · have hr := hpos r (by simp)
          have hhs : barHomotopySingle (1 :: r :: rest') = [] := by simp [barHomotopySingle]
          rw [hhs, dS_cons, barHom_cons, hom_map_one]
          simp [barHomotopySingle, show 2 ≤ 1 + r by omega, chainScale,
            show 1 + r - 1 = r by omega]
  · intro α β
    exact dsq α β
  · -- finite decreasing filtration
    intro C N F hgr x hx
    have idem : ∀ e, C.add e e = e → e = C.zero := by
      intro e he
      calc e = C.add e (C.add e (C.neg e)) := by rw [C.add_neg, C.add_zero]
        _ = C.add (C.add e e) (C.neg e) := by rw [C.add_assoc]
        _ = C.zero := by rw [he, C.add_neg]
    have neg_add : ∀ a, C.add (C.neg a) a = C.zero := by
      intro a
      apply idem
      have h1 : C.add (C.add (C.neg a) a) (C.neg a) = C.neg a := by
        rw [C.add_assoc, C.add_neg, C.add_zero]
      rw [← C.add_assoc, h1]
    have zero_add : ∀ a, C.add C.zero a = a := by
      intro a
      rw [← C.add_neg a, C.add_assoc, neg_add, C.add_zero]
    have neg_zero : C.neg C.zero = C.zero := by
      rw [← zero_add (C.neg C.zero), C.add_neg]
    have P : ∀ k, k ≤ N → ∀ x, F.mem (N - k) x → C.d x = C.zero → ∃ y, x = C.d y := by
      intro k
      induction k with
      | zero =>
        intro _ x hx _
        refine ⟨C.zero, ?_⟩
        rw [F.bot_eq x (by simpa using hx), C.d_zero]
      | succ k ih =>
        intro hk x hx hdx
        have hl : N - (k + 1) < N := by omega
        obtain ⟨y, _, hy⟩ := hgr (N - (k + 1)) hl x hx (by rw [hdx]; exact F.zero_mem _)
        have hl1 : N - (k + 1) + 1 = N - k := by omega
        rw [hl1] at hy
        obtain ⟨y', hy'⟩ := ih (by omega) _ hy (by
          rw [C.d_add, hdx, C.d_neg, C.d_sq, neg_zero, zero_add])
        refine ⟨C.add y' y, ?_⟩
        rw [C.d_add, ← hy', C.add_assoc, neg_add, C.add_zero]
    exact P N le_rfl x (by simpa using F.top_eq x) hx
  · intro m α ⟨hpos, hsum⟩
    subst hsum
    induction α with
    | nil => simp
    | cons x l ih =>
      have hx := hpos x (List.mem_cons_self ..)
      have := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
      simp [listSum_cons]; omega
  · intro C D f FC FD hstage
    have monoC : ∀ p k x, FC.mem p x → FC.mem (p + k) x := by
      intro p k x h; induction k with
      | zero => simpa using h
      | succ k ih => exact FC.monotone _ _ ih
    have monoD : ∀ p k y, FD.mem p y → FD.mem (p + k) y := by
      intro p k y h; induction k with
      | zero => simpa using h
      | succ k ih => exact FD.monotone _ _ ih
    refine ⟨fun y hy => ?_, fun x hx hz => ?_⟩
    · obtain ⟨p, hp⟩ := FD.exhaustive y
      obtain ⟨x, _, hx, z, _, hz⟩ := (hstage p).1 y hp hy
      exact ⟨x, hx, z, hz⟩
    · obtain ⟨z, hz⟩ := hz
      obtain ⟨p, hp⟩ := FC.exhaustive x
      obtain ⟨q, hq⟩ := FD.exhaustive z
      have hxp : FC.mem (p + q) x := monoC p q x hp
      have hzq : FD.mem (p + q) z := by rw [Nat.add_comm]; exact monoD q p z hq
      obtain ⟨w, _, hw⟩ := (hstage (p + q)).2 x hxp hx ⟨z, hzq, hz⟩
      exact ⟨w, hw⟩
