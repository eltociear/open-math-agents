import OMAStatements.S_mo_296423
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Pi

namespace OMA.P_mo_296423

open OMA.S_mo_296423

universe u

theorem homog_sum {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) {ι : Type}
    (s : Finset ι) (f : ι → S) (d : ℤ) (h : ∀ i, G.homog d (f i)) :
    G.homog d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.homog_zero d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact G.homog_add (h i) ih

theorem homog_pow {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) (j : Fin (r + 1))
    (e : ℕ) : G.homog (e : ℤ) (G.gen j ^ e) := by
  induction e with
  | zero => simpa using G.homog_one
  | succ e ih =>
    have h := G.homog_mul ih (G.gen_deg j)
    rw [pow_succ, Nat.cast_succ]
    exact h

theorem W {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) (m : ℕ) :
    ∃ (L : ℕ) (w : Fin L → S), (∀ l, G.homog (m : ℤ) (w l)) ∧
      ∀ (e : ℕ) (s : S), G.homog ((e : ℤ) + (m : ℤ)) s →
        ∃ c : Fin L → S, (∀ l, G.homog (e : ℤ) (c l)) ∧ s = ∑ l, c l * w l := by
  induction m with
  | zero =>
    exact ⟨1, fun _ => 1, fun _ => by simpa using G.homog_one, fun e s hs =>
      ⟨fun _ => s, fun _ => by simpa using hs, by simp⟩⟩
  | succ m ih =>
    obtain ⟨L, w, hw, hspan⟩ := ih
    refine ⟨L * (r + 1),
      fun q => w (finProdFinEquiv.symm q).1 * G.gen (finProdFinEquiv.symm q).2, ?_, ?_⟩
    · intro q
      have h := G.homog_mul (hw (finProdFinEquiv.symm q).1) (G.gen_deg (finProdFinEquiv.symm q).2)
      rw [Nat.cast_succ]
      exact h
    · intro e s hs
      have hs' : G.homog (((e + m : ℕ) : ℤ) + 1) s := by
        have e1 : (((e + m : ℕ) : ℤ) + 1) = (e : ℤ) + ((m + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [e1]
        exact hs
      obtain ⟨c, hc, hsc⟩ := G.gen_deg1 (e + m) s hs'
      have hc' : ∀ j, ∃ c' : Fin L → S, (∀ l, G.homog (e : ℤ) (c' l)) ∧ c j = ∑ l, c' l * w l := by
        intro j
        have h := hc j
        rw [Nat.cast_add] at h
        exact hspan e (c j) h
      choose c' hc'1 hc'2 using hc'
      have key : ∀ F : Fin L × Fin (r + 1) → S,
          ∑ q : Fin (L * (r + 1)), F (finProdFinEquiv.symm q) =
            ∑ j : Fin (r + 1), ∑ l : Fin L, F (l, j) := by
        intro F
        rw [Equiv.sum_comp finProdFinEquiv.symm F, Fintype.sum_prod_type_right]
      refine ⟨fun q => c' (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1,
        fun q => hc'1 _ _, ?_⟩
      refine hsc.trans ?_
      refine Eq.trans ?_ (key (fun p => c' p.2 p.1 * (w p.1 * G.gen p.2))).symm
      refine Finset.sum_congr rfl fun j _ => ?_
      show c j * G.gen j = ∑ l, c' j l * (w l * G.gen j)
      rw [hc'2 j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring

/-- Composition of graded homomorphisms. -/
def comp {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r} {P Q M : GradedModule G}
    (f : GradedHom Q M) (g : GradedHom P Q) : GradedHom P M where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_smul a x := by rw [g.map_smul, f.map_smul]
  map_homog h := f.map_homog (g.map_homog h)

theorem ev_proj {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r} {P M : GradedModule G}
    (f : GradedHom P M) (h : IsEventuallySurj f) : IsProjSurj f := by
  obtain ⟨d₀, hd₀⟩ := h
  intro j d m hm
  refine ⟨(d₀ - d).toNat, ?_⟩
  have h1 : d₀ ≤ d + ((d₀ - d).toNat : ℤ) := by
    have := Int.self_le_toNat (d₀ - d)
    linarith
  have h2 : M.homog (d + ((d₀ - d).toNat : ℤ)) (M.smul (G.gen j ^ (d₀ - d).toNat) m) := by
    have h3 := M.homog_smul (homog_pow G j (d₀ - d).toNat) hm
    rw [add_comm (((d₀ - d).toNat : ℤ)) d] at h3
    exact h3
  exact hd₀ _ h1 _ h2

theorem part1 {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) (M : GradedModule G)
    (hM : IsFinGen M) :
    ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M), IsGradedSurj f := by
  classical
  letI := M.addCommGroup
  obtain ⟨k, deg, gen, hgen, hspan⟩ := hM
  have hadd : ∀ (a : S) (x y : M.carrier), M.smul a (x + y) = M.smul a x + M.smul a y :=
    M.smul_add
  have hadd' : ∀ (a b : S) (x : M.carrier), M.smul (a + b) x = M.smul a x + M.smul b x :=
    M.add_smul
  have hsz : ∀ a : S, M.smul a (0 : M.carrier) = 0 := by
    intro a
    have h := hadd a 0 0
    rw [add_zero] at h
    simpa using h
  have hsum : ∀ (a : S) (s : Finset (Fin k)) (g : Fin k → M.carrier),
      M.smul a (∑ i ∈ s, g i) = ∑ i ∈ s, M.smul a (g i) := by
    intro a s g
    induction s using Finset.induction_on with
    | empty => simpa using hsz a
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
  have hz : ∀ d : ℤ, M.homog d (0 : M.carrier) := M.homog_zero
  have hha : ∀ (d : ℤ) (x y : M.carrier), M.homog d x → M.homog d y → M.homog d (x + y) :=
    fun d x y hx hy => M.homog_add hx hy
  have hhs : ∀ (d : ℤ) (s : Finset (Fin k)) (g : Fin k → M.carrier),
      (∀ i, M.homog d (g i)) → M.homog d (∑ i ∈ s, g i) := by
    intro d s g hg
    induction s using Finset.induction_on with
    | empty => simpa using hz d
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hha d _ _ (hg i) ih
  refine ⟨k, fun i => -deg i,
    ⟨fun (c : Fin k → S) => ∑ i, M.smul (c i) (gen i), ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    show ∑ i, M.smul (x i + y i) (gen i) =
      (∑ i, M.smul (x i) (gen i)) + ∑ i, M.smul (y i) (gen i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hadd' _ _ _
  · intro a x
    show ∑ i, M.smul (a * x i) (gen i) = M.smul a (∑ i, M.smul (x i) (gen i))
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => M.mul_smul _ _ _
  · intro d x hx
    have hx' : ∀ i, G.homog (d + -deg i) (x i) := hx
    apply hhs
    intro i
    have h1 : M.homog (d + -deg i + deg i) (M.smul (x i) (gen i)) :=
      M.homog_smul (hx' i) (hgen i)
    have e : d + -deg i + deg i = d := by ring
    rw [e] at h1
    exact h1
  · intro d m hm
    obtain ⟨c, hc, hmc⟩ := hspan d m hm
    have hp : ∀ i, G.homog (d + -deg i) (c i) := by
      intro i
      have h := hc i
      rw [sub_eq_add_neg] at h
      exact h
    exact ⟨c, hp, hmc.symm⟩

theorem part2 {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) (k : ℕ) (n : Fin k → ℤ)
    (N : ℤ) (hN : ∀ i, N ≤ n i) :
    ∃ (K : ℕ) (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
      IsEventuallySurj g := by
  have hW := fun i => W G (n i - N).toNat
  choose L w hw hspan using hW
  have hcast : ∀ i, (((n i - N).toNat : ℕ) : ℤ) = n i - N := fun i =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (hN i))
  let J := (i : Fin k) × Fin (L i)
  let eq : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J,
    ⟨fun (p : Fin (Fintype.card J) → S) => fun i => ∑ l : Fin (L i), p (eq ⟨i, l⟩) * w i l,
      ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    funext i
    show ∑ l : Fin (L i), (x (eq ⟨i, l⟩) + y (eq ⟨i, l⟩)) * w i l =
      (∑ l : Fin (L i), x (eq ⟨i, l⟩) * w i l) + ∑ l : Fin (L i), y (eq ⟨i, l⟩) * w i l
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · intro a x
    funext i
    show ∑ l : Fin (L i), (a * x (eq ⟨i, l⟩)) * w i l =
      a * ∑ l : Fin (L i), x (eq ⟨i, l⟩) * w i l
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · intro d x hx
    have hx' : ∀ q, G.homog (d + N) (x q) := hx
    have goal' : ∀ i, G.homog (d + n i) (∑ l : Fin (L i), x (eq ⟨i, l⟩) * w i l) := by
      intro i
      apply homog_sum
      intro l
      have h := G.homog_mul (hx' (eq ⟨i, l⟩)) (hw i l)
      rw [hcast i] at h
      have e : d + N + (n i - N) = d + n i := by ring
      rw [e] at h
      exact h
    exact goal'
  · unfold IsEventuallySurj
    refine ⟨-N, ?_⟩
    intro d hd m hm
    have hm' : ∀ i, G.homog (d + n i) (m i) := hm
    have hE : (((d + N).toNat : ℕ) : ℤ) = d + N := Int.toNat_of_nonneg (by linarith)
    have hc : ∀ i, ∃ c : Fin (L i) → S,
        (∀ l, G.homog (d + N) (c l)) ∧ m i = ∑ l, c l * w i l := by
      intro i
      have h0 : G.homog ((((d + N).toNat : ℕ) : ℤ) + (((n i - N).toNat : ℕ) : ℤ)) (m i) := by
        rw [hE, hcast i]
        have e : d + N + (n i - N) = d + n i := by ring
        rw [e]
        exact hm' i
      have h := hspan i (d + N).toNat (m i) h0
      rw [hE] at h
      exact h
    choose c hc1 hc2 using hc
    have hp : ∀ q : Fin (Fintype.card J), G.homog (d + N) (c (eq.symm q).1 (eq.symm q).2) :=
      fun q => hc1 _ _
    refine ⟨fun q => c (eq.symm q).1 (eq.symm q).2, hp, ?_⟩
    funext i
    show ∑ l : Fin (L i), c (eq.symm (eq ⟨i, l⟩)).1 (eq.symm (eq ⟨i, l⟩)).2 * w i l = m i
    rw [hc2 i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Equiv.symm_apply_apply]

theorem part3 {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) (M : GradedModule G)
    (hM : IsFinGen M) :
    ∃ (N : ℤ) (K : ℕ) (h : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M),
      IsEventuallySurj h ∧ IsProjSurj h := by
  obtain ⟨k, n, f, hf⟩ := part1 G M hM
  have hN : ∀ i, -(∑ i, |n i|) ≤ n i := by
    intro i
    have h1 : |n i| ≤ ∑ i, |n i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (n i)) (Finset.mem_univ i)
    have h2 := neg_abs_le (n i)
    linarith
  obtain ⟨K, g, hg⟩ := part2 G k n _ hN
  have hev : IsEventuallySurj (comp f g) := by
    obtain ⟨d₀, hd₀⟩ := hg
    unfold IsEventuallySurj
    refine ⟨d₀, fun d hd m hm => ?_⟩
    obtain ⟨q, hq, hfq⟩ := hf d m hm
    obtain ⟨p, hp, hgp⟩ := hd₀ d hd q hq
    refine ⟨p, hp, ?_⟩
    show f.toFun (g.toFun p) = m
    rw [hgp, hfq]
  exact ⟨_, K, comp f g, hev, ev_proj _ hev⟩

theorem part4 {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) (h10 : (1 : S) ≠ 0)
    (N : ℤ) (K : ℕ)
    (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
      (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1))) :
    ¬ IsGradedSurj f := by
  intro hs
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin K → S) →ₗ[S] (Fin 2 → S), ∀ x, φ x = f.toFun x :=
    ⟨{ toFun := f.toFun, map_add' := f.map_add, map_smul' := f.map_smul }, fun x => rfl⟩
  by_cases hN : N ≤ 0
  · have ht : ∀ i : Fin 2, G.homog (-1 + (if i.1 = 0 then (0 : ℤ) else 1))
        (if i.1 = 0 then (0 : S) else 1) := by
      intro i
      by_cases hi : i.1 = 0
      · rw [if_pos hi, if_pos hi]
        exact G.homog_zero _
      · rw [if_neg hi, if_neg hi]
        have e : (-1 : ℤ) + 1 = 0 := by norm_num
        rw [e]
        exact G.homog_one
    obtain ⟨p, hp, hfp⟩ : ∃ p : Fin K → S, (∀ q, G.homog (-1 + N) (p q)) ∧
        f.toFun p = (fun i : Fin 2 => if i.1 = 0 then (0 : S) else 1) := hs (-1) _ ht
    have hp0 : p = 0 := funext fun q => G.homog_neg_eq_zero (by linarith) (hp q)
    have h1 : φ p = fun i : Fin 2 => if i.1 = 0 then (0 : S) else 1 := (hφ p).trans hfp
    rw [hp0, map_zero] at h1
    have h : (0 : S) = if ((1 : Fin 2).1 = 0) then (0 : S) else 1 := congrFun h1 (1 : Fin 2)
    rw [if_neg (show ¬ ((1 : Fin 2).1 = 0) by decide)] at h
    exact h10 h.symm
  · have hN' : 0 < N := by linarith
    have ht : ∀ i : Fin 2, G.homog (0 + (if i.1 = 0 then (0 : ℤ) else 1))
        (if i.1 = 0 then (1 : S) else 0) := by
      intro i
      by_cases hi : i.1 = 0
      · rw [if_pos hi, if_pos hi]
        simpa using G.homog_one
      · rw [if_neg hi, if_neg hi]
        exact G.homog_zero _
    obtain ⟨p, hp, hfp⟩ : ∃ p : Fin K → S, (∀ q, G.homog (0 + N) (p q)) ∧
        f.toFun p = (fun i : Fin 2 => if i.1 = 0 then (1 : S) else 0) := hs 0 _ ht
    have hbasis : ∀ q : Fin K, φ (fun j => if q = j then (1 : S) else 0) (0 : Fin 2) = 0 := by
      intro q
      have hh : ∀ j : Fin K, G.homog (-N + N) (if q = j then (1 : S) else 0) := by
        intro j
        by_cases hj : q = j
        · rw [if_pos hj, neg_add_cancel]
          exact G.homog_one
        · rw [if_neg hj]
          exact G.homog_zero _
      have h2 : ∀ i : Fin 2, G.homog (-N + (if i.1 = 0 then (0 : ℤ) else 1))
          (f.toFun (fun j => if q = j then (1 : S) else 0) i) := f.map_homog hh
      have h3 : G.homog (-N + 0) (f.toFun (fun j => if q = j then (1 : S) else 0) (0 : Fin 2)) :=
        h2 0
      rw [hφ]
      exact G.homog_neg_eq_zero (by linarith) h3
    have hsum : φ p = ∑ q, p q • φ (fun j => if q = j then (1 : S) else 0) :=
      LinearMap.pi_apply_eq_sum_univ φ p
    have h1 : φ p (0 : Fin 2) = 0 := by
      rw [hsum, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro q _
      rw [Pi.smul_apply, smul_eq_mul, hbasis q, mul_zero]
    have h2 : φ p (0 : Fin 2) = 1 := by
      rw [hφ, hfp]
      rfl
    exact h10 (h2.symm.trans h1)

end OMA.P_mo_296423

/-- Finitely generated graded modules are quotients of mixed twists; degree-one generation gives finitely many degree-m elements spanning all higher degrees, yielding the single-twist eventually surjective map; sharpness by a degree count on basis vectors. -/
theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S _ r G
  refine ⟨fun M hM => OMA.P_mo_296423.part1 G M hM, ?_,
    fun M hM => OMA.P_mo_296423.part3 G M hM,
    fun h N K f => OMA.P_mo_296423.part4 G h N K f⟩
  intro k n N hN
  obtain ⟨K, g, hg⟩ := OMA.P_mo_296423.part2 G k n N hN
  exact ⟨K, g, hg, OMA.P_mo_296423.ev_proj g hg⟩
