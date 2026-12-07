import OMAStatements.S_mo_142181
import Mathlib

open Finset Filter
open scoped BigOperators Topology

namespace OMA.Sol142181
open OMA.S_mo_142181

variable {n : ℕ}

noncomputable def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma mass_eq (p : ℝ) (G : Sample n) : mass p G = ∏ e : Edge n, wt p (G e) := rfl

lemma sum_prod_fn (g : Edge n → Bool → ℝ) :
    ∑ G : Sample n, ∏ e, g e (G e) = ∏ e, (g e true + g e false) := by
  have h := Finset.prod_univ_sum (fun _ : Edge n => (Finset.univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  apply Finset.prod_congr rfl
  intro e _
  simp

lemma total (p : ℝ) : ∑ G : Sample n, mass p G = 1 := by
  simp only [mass_eq]
  rw [sum_prod_fn (fun _ b => wt p b)]
  simp [wt]

lemma mass_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (G : Sample n) : 0 ≤ mass p G := by
  rw [mass_eq]
  apply Finset.prod_nonneg
  intro e _
  unfold wt
  split_ifs
  · exact h0
  · linarith

def mix (A : Edge n → Prop) [DecidablePred A] (ω ω' : Sample n) : Sample n :=
  fun e => if A e then ω e else ω' e

lemma mass_mix (p : ℝ) (A : Edge n → Prop) [DecidablePred A] (ω ω' : Sample n) :
    mass p (mix A ω ω') * mass p (mix A ω' ω) = mass p ω * mass p ω' := by
  simp only [mass_eq]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : A e <;> simp [mix, h, mul_comm]

lemma mix_mix (A : Edge n → Prop) [DecidablePred A] (ω ω' : Sample n) :
    mix A (mix A ω ω') (mix A ω' ω) = ω := by
  funext e
  by_cases h : A e <;> simp [mix, h]

lemma indep (p : ℝ) (A : Edge n → Prop) [DecidablePred A] (f g : Sample n → ℝ)
    (hf : ∀ ω ω', f (mix A ω ω') = f ω) (hg : ∀ ω ω', g (mix A ω ω') = g ω') :
    ∑ ω, mass p ω * (f ω * g ω) = (∑ ω, mass p ω * f ω) * (∑ ω, mass p ω * g ω) := by
  let Φ : Sample n × Sample n → Sample n × Sample n :=
    fun x => (mix A x.1 x.2, mix A x.2 x.1)
  have hΦ : Function.Involutive Φ := by
    intro x
    simp only [Φ]
    rw [mix_mix, mix_mix]
  let h : Sample n × Sample n → ℝ := fun x => mass p x.1 * mass p x.2 * (f x.1 * g x.1)
  have e1 : ∑ ω, mass p ω * (f ω * g ω) = ∑ x, h x := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [h]
    rw [← Finset.sum_mul, ← Finset.mul_sum, total]
    ring
  have e2 : ∑ x, h x = ∑ x, h (Φ x) := (Equiv.sum_comp hΦ.toPerm h).symm
  have e3 : ∑ x, h (Φ x) = (∑ ω, mass p ω * f ω) * (∑ ω, mass p ω * g ω) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ω _
    apply Finset.sum_congr rfl
    intro ω' _
    simp only [h, Φ]
    rw [mass_mix, hf, hg]
    ring
  rw [e1, e2, e3]

lemma exp_coord (p : ℝ) (e : Edge n) :
    ∑ G : Sample n, mass p G * (if G e then (1:ℝ) else 0) = p := by
  have h : ∀ G : Sample n, mass p G * (if G e then (1:ℝ) else 0) =
      ∏ x, (wt p (G x) * (if x = e then (if G x then (1:ℝ) else 0) else 1)) := by
    intro G
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [mass_eq]
  simp only [h]
  rw [sum_prod_fn (fun x b => wt p b * (if x = e then (if b then (1:ℝ) else 0) else 1))]
  trans ∏ x : Edge n, (if x = e then p else 1)
  · apply Finset.prod_congr rfl
    intro x _
    by_cases hx : x = e <;> simp [hx, wt]
  · simp

lemma adj_edge (a b : Fin n) (hab : a ≠ b) :
    ∃ e : Edge n, (∀ G : Sample n, adj G a b = G e) ∧
      ((e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = b ∧ e.1.2 = a)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨⟨(a, b), h⟩, fun G => by simp [adj, h], Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(b, a), h⟩, fun G => by simp [adj, h, not_lt_of_gt h], Or.inr ⟨rfl, rfl⟩⟩

def touch (w : Fin n) (e : Edge n) : Prop := e.1.1 = w ∨ e.1.2 = w

instance (w : Fin n) : DecidablePred (touch w) := fun e => by
  unfold touch; infer_instance

lemma adj_mix_touch (w a b : Fin n) (ω ω' : Sample n) (hab : a ≠ b) (h : a = w ∨ b = w) :
    adj (mix (touch w) ω ω') a b = adj ω a b := by
  obtain ⟨e, he, hc⟩ := adj_edge a b hab
  rw [he, he]
  have ht : touch w e := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h <;> simp [touch, *]
  simp [mix, ht]

lemma adj_mix_notouch (w a b : Fin n) (ω ω' : Sample n) (hab : a ≠ b) (ha : a ≠ w)
    (hb : b ≠ w) : adj (mix (touch w) ω ω') a b = adj ω' a b := by
  obtain ⟨e, he, hc⟩ := adj_edge a b hab
  rw [he, he]
  have ht : ¬ touch w e := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [touch, *]
  simp [mix, ht]

noncomputable def xi (G : Sample n) (a b : Fin n) : ℝ := if adj G a b then 1 else 0

lemma exp_xi (p : ℝ) (a b : Fin n) (hab : a ≠ b) :
    ∑ G : Sample n, mass p G * xi G a b = p := by
  obtain ⟨e, he, _⟩ := adj_edge a b hab
  simp only [xi, he]
  exact exp_coord p e

lemma exp_xi2 (p : ℝ) (u w v : Fin n) (huw : u ≠ w) (hwv : w ≠ v) (huv : u ≠ v) :
    ∑ G : Sample n, mass p G * (xi G u w * xi G w v) = p * p := by
  rw [indep p (touch u) (fun G => xi G u w) (fun G => xi G w v), exp_xi p u w huw,
    exp_xi p w v hwv]
  · intro ω ω'
    simp only [xi]
    rw [adj_mix_touch u u w ω ω' huw (Or.inl rfl)]
  · intro ω ω'
    simp only [xi]
    rw [adj_mix_notouch u w v ω ω' hwv (Ne.symm huw) (Ne.symm huv)]

lemma exp_one_sub (p : ℝ) (u w v : Fin n) (huw : u ≠ w) (hwv : w ≠ v) (huv : u ≠ v) :
    ∑ G : Sample n, mass p G * (1 - xi G u w * xi G w v) = 1 - p * p := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [total, exp_xi2 p u w v huw hwv huv]

lemma exp_prod (p : ℝ) (u v : Fin n) (huv : u ≠ v) (T : Finset (Fin n)) :
    (∀ w ∈ T, w ≠ u ∧ w ≠ v) →
    ∑ G : Sample n, mass p G * ∏ w ∈ T, (1 - xi G u w * xi G w v) = (1 - p * p) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => intro _; simp [total]
  | insert a s ha ih =>
    intro hT
    have hau := (hT a (Finset.mem_insert_self a s)).1
    have hav := (hT a (Finset.mem_insert_self a s)).2
    have hs : ∀ w ∈ s, w ≠ u ∧ w ≠ v := fun w hw => hT w (Finset.mem_insert_of_mem hw)
    simp only [Finset.prod_insert ha]
    rw [indep p (touch a) (fun G => 1 - xi G u a * xi G a v)
      (fun G => ∏ w ∈ s, (1 - xi G u w * xi G w v)), ih hs,
      exp_one_sub p u a v (Ne.symm hau) hav huv, Finset.card_insert_of_notMem ha, pow_succ']
    · intro ω ω'
      simp only [xi]
      rw [adj_mix_touch a u a ω ω' (Ne.symm hau) (Or.inr rfl),
        adj_mix_touch a a v ω ω' hav (Or.inl rfl)]
    · intro ω ω'
      apply Finset.prod_congr rfl
      intro w hw
      have hwa : w ≠ a := fun h => ha (h ▸ hw)
      simp only [xi]
      rw [adj_mix_notouch a u w ω ω' (Ne.symm (hs w hw).1) (Ne.symm hau) hwa,
        adj_mix_notouch a w v ω ω' (hs w hw).2 hwa (Ne.symm hav)]

lemma xi_fac_nonneg (G : Sample n) (u w v : Fin n) : 0 ≤ 1 - xi G u w * xi G w v := by
  unfold xi
  split_ifs <;> norm_num

noncomputable def tm (G : Sample n) (u v : Fin n) : ℝ :=
  if u ≠ v then ∏ w ∈ (Finset.univ.erase u).erase v, (1 - xi G u w * xi G w v) else 0

lemma tm_nonneg (G : Sample n) (u v : Fin n) : 0 ≤ tm G u v := by
  unfold tm
  split_ifs
  · exact Finset.prod_nonneg (fun w _ => xi_fac_nonneg G u w v)
  · exact le_refl _

noncomputable def b1 (G : Sample n) : ℝ := ∑ u, ∑ v, tm G u v

lemma b1_nonneg (G : Sample n) : 0 ≤ b1 G :=
  Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => tm_nonneg G u v))

lemma b1_ge (G : Sample n) (hG : ¬ HasShortPaths G) : 1 ≤ b1 G := by
  have : ∃ u v, u ≠ v ∧ ¬(adj G u v = true ∨ ∃ w, adj G u w = true ∧ adj G w v = true) := by
    by_contra hc
    apply hG
    intro u v huv
    by_contra h2
    exact hc ⟨u, v, huv, h2⟩
  obtain ⟨u, v, huv, h2⟩ := this
  have ht : tm G u v = 1 := by
    unfold tm
    rw [if_pos huv]
    apply Finset.prod_eq_one
    intro w _
    have h3 : ¬(adj G u w = true ∧ adj G w v = true) := fun h => h2 (Or.inr ⟨w, h⟩)
    unfold xi
    by_cases a1 : adj G u w = true <;> by_cases a2 : adj G w v = true <;> simp_all
  have s1 : tm G u v ≤ ∑ v', tm G u v' :=
    Finset.single_le_sum (f := fun v' => tm G u v') (fun v' _ => tm_nonneg G u v')
      (Finset.mem_univ v)
  have s2 : ∑ v', tm G u v' ≤ b1 G :=
    Finset.single_le_sum (f := fun u' => ∑ v', tm G u' v')
      (fun u' _ => Finset.sum_nonneg (fun v' _ => tm_nonneg G u' v')) (Finset.mem_univ u)
  linarith

lemma exp_tm {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u v : Fin n) :
    ∑ G : Sample n, mass p G * tm G u v ≤ (1 - p * p) ^ (n - 2) := by
  have hs : 0 ≤ 1 - p * p := by nlinarith
  by_cases huv : u ≠ v
  · simp only [tm, if_pos huv]
    rw [exp_prod p u v huv]
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact le_of_eq rfl
    · intro w hw
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      exact ⟨hw.2.1, hw.1⟩
  · simp only [tm, if_neg huv, mul_zero, Finset.sum_const_zero]
    exact pow_nonneg hs _

lemma exp_b1 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ G : Sample n, mass p G * b1 G ≤ (n : ℝ) * n * (1 - p * p) ^ (n - 2) := by
  have e : ∑ G : Sample n, mass p G * b1 G = ∑ u, ∑ v, ∑ G : Sample n, mass p G * tm G u v := by
    simp only [b1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  rw [e]
  calc ∑ u : Fin n, ∑ v : Fin n, ∑ G : Sample n, mass p G * tm G u v
      ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 - p * p) ^ (n - 2) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => exp_tm h0 h1 u v))
    _ = (n : ℝ) * n * (1 - p * p) ^ (n - 2) := by
        simp [mul_assoc]

/-! ### Edge permutation induced by a vertex permutation -/

def em (f : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  if h : f e.1.1 < f e.1.2 then ⟨(f e.1.1, f e.1.2), h⟩
  else ⟨(f e.1.2, f e.1.1), lt_of_le_of_ne (not_lt.mp h)
    (fun h' => e.2.ne' (f.injective h'))⟩

lemma em_em (f : Equiv.Perm (Fin n)) (e : Edge n) : em f.symm (em f e) = e := by
  by_cases h : f e.1.1 < f e.1.2
  · have h1 : em f e = ⟨(f e.1.1, f e.1.2), h⟩ := dif_pos h
    rw [h1]
    unfold em
    simp [e.2]
  · have h1 : em f e = ⟨(f e.1.2, f e.1.1), lt_of_le_of_ne (not_lt.mp h)
        (fun h' => e.2.ne' (f.injective h'))⟩ := dif_neg h
    rw [h1]
    unfold em
    simp [not_lt_of_gt e.2]

lemma em_em' (f : Equiv.Perm (Fin n)) (e : Edge n) : em f (em f.symm e) = e := by
  simpa using em_em f.symm e

def emEquiv (f : Equiv.Perm (Fin n)) : Edge n ≃ Edge n :=
  ⟨em f, em f.symm, em_em f, em_em' f⟩

def smEquiv (f : Equiv.Perm (Fin n)) : Sample n ≃ Sample n :=
  ⟨fun H e => H (em f e), fun H e => H (em f.symm e),
    fun H => by funext e; simp [em_em'], fun H => by funext e; simp [em_em]⟩

lemma adj_em (f : Equiv.Perm (Fin n)) (H : Sample n) (e : Edge n) :
    adj H (f e.1.1) (f e.1.2) = H (em f e) := by
  by_cases h : f e.1.1 < f e.1.2
  · simp [adj, em, h]
  · have h2 : f e.1.2 < f e.1.1 := lt_of_le_of_ne (not_lt.mp h)
      (fun h' => e.2.ne' (f.injective h'))
    simp [adj, em, h, h2]

noncomputable def kp (c a b : Bool) : ℝ := if a = c ∧ b = !c then 0 else 1

noncomputable def kap (c : Bool) (f : Equiv.Perm (Fin n)) (G H : Sample n) : ℝ :=
  ∏ e : Edge n, kp c (G e) (H (em f e))

lemma kap_nonneg (c : Bool) (f : Equiv.Perm (Fin n)) (G H : Sample n) : 0 ≤ kap c f G H := by
  unfold kap kp
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> norm_num

lemma kap_inner (p : ℝ) (c : Bool) (f : Equiv.Perm (Fin n)) (G : Sample n) :
    ∑ H : Sample n, mass p H * kap c f G H =
      ∏ e : Edge n, (wt p true * kp c (G e) true + wt p false * kp c (G e) false) := by
  rw [← sum_prod_fn (fun e b => wt p b * kp c (G e) b)]
  rw [← Equiv.sum_comp (smEquiv f) (fun H' : Sample n => ∏ e, wt p (H' e) * kp c (G e) (H' e))]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.prod_mul_distrib]
  unfold kap
  congr 1
  rw [mass_eq]
  exact (Equiv.prod_comp (emEquiv f) (fun e => wt p (H e))).symm

lemma kap_val (p : ℝ) (c : Bool) (f : Equiv.Perm (Fin n)) :
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * kap c f G H =
      (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
  have e1 : ∀ G : Sample n, ∑ H : Sample n, mass p G * mass p H * kap c f G H =
      ∏ e : Edge n, (wt p (G e) *
        (wt p true * kp c (G e) true + wt p false * kp c (G e) false)) := by
    intro G
    rw [Finset.prod_mul_distrib, ← kap_inner, ← mass_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro H _
    ring
  simp only [e1]
  rw [sum_prod_fn (fun _ a => wt p a *
        (wt p true * kp c a true + wt p false * kp c a false))]
  rw [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro e _
  cases c <;> simp [wt, kp] <;> ring

/-! ### Pointwise bound -/

lemma lip (G H : Sample n) (f : Equiv.Perm (Fin n)) (u v : Fin n) :
    metricDistance H (f u) (f v) ≤ 2 * metricDistance G u v ∧
      metricDistance G u v ≤ 2 * metricDistance H (f u) (f v) := by
  unfold metricDistance
  by_cases h : u = v
  · simp [h]
  · have h' : f u ≠ f v := fun h' => h (f.injective h')
    rw [if_neg h, if_neg h']
    constructor <;> split_ifs <;> omega

lemma kap_one_true (f : Equiv.Perm (Fin n)) (G H : Sample n)
    (h1 : ¬ ∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1) :
    kap true f G H = 1 := by
  unfold kap kp
  apply Finset.prod_eq_one
  intro e _
  rw [if_neg]
  rintro ⟨hGe, hHe⟩
  apply h1
  refine ⟨e.1.1, e.1.2, ?_, ?_⟩
  · unfold metricDistance
    have hne : f e.1.1 ≠ f e.1.2 := fun h' => e.2.ne (f.injective h')
    rw [if_neg hne, adj_em]
    simp at hHe
    simp [hHe]
  · unfold metricDistance
    rw [if_neg e.2.ne]
    have : adj G e.1.1 e.1.2 = G e := by simp [adj, e.2]
    simp [this, hGe]

lemma kap_one_false (f : Equiv.Perm (Fin n)) (G H : Sample n)
    (h1 : ¬ ∃ u v, metricDistance G u v = 2 ∧ metricDistance H (f u) (f v) = 1) :
    kap false f G H = 1 := by
  unfold kap kp
  apply Finset.prod_eq_one
  intro e _
  rw [if_neg]
  rintro ⟨hGe, hHe⟩
  apply h1
  refine ⟨e.1.1, e.1.2, ?_, ?_⟩
  · unfold metricDistance
    rw [if_neg e.2.ne]
    have : adj G e.1.1 e.1.2 = G e := by simp [adj, e.2]
    simp [this, hGe]
  · unfold metricDistance
    have hne : f e.1.1 ≠ f e.1.2 := fun h' => e.2.ne (f.injective h')
    rw [if_neg hne, adj_em]
    simp at hHe
    simp [hHe]

open Classical in
lemma ptwise (G H : Sample n) :
    (if HasDistortion G H then (0:ℝ) else 1) ≤
      b1 G + b1 H + ∑ f : Equiv.Perm (Fin n), kap true f G H +
        ∑ f : Equiv.Perm (Fin n), kap false f G H := by
  have n1 := b1_nonneg G
  have n2 := b1_nonneg H
  have n3 : 0 ≤ ∑ f : Equiv.Perm (Fin n), kap true f G H :=
    Finset.sum_nonneg (fun f _ => kap_nonneg true f G H)
  have n4 : 0 ≤ ∑ f : Equiv.Perm (Fin n), kap false f G H :=
    Finset.sum_nonneg (fun f _ => kap_nonneg false f G H)
  by_cases hd : HasDistortion G H
  · rw [if_pos hd]; linarith
  rw [if_neg hd]
  by_cases hG : HasShortPaths G
  swap
  · have := b1_ge G hG; linarith
  by_cases hH : HasShortPaths H
  swap
  · have := b1_ge H hH; linarith
  have hex : ∃ f : Equiv.Perm (Fin n),
      ¬((∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1) ∧
        (∃ u v, metricDistance G u v = 2 ∧ metricDistance H (f u) (f v) = 1)) := by
    by_contra hcon
    apply hd
    refine ⟨hG, hH, fun f => ⟨lip G H f, ?_⟩⟩
    by_contra h
    exact hcon ⟨f, h⟩
  obtain ⟨f, hf⟩ := hex
  rcases not_and_or.mp hf with h1 | h2
  · have hk := kap_one_true f G H h1
    have := Finset.single_le_sum (f := fun f : Equiv.Perm (Fin n) => kap true f G H)
      (fun f _ => kap_nonneg true f G H) (Finset.mem_univ f)
    linarith
  · have hk := kap_one_false f G H h2
    have := Finset.single_le_sum (f := fun f : Equiv.Perm (Fin n) => kap false f G H)
      (fun f _ => kap_nonneg false f G H) (Finset.mem_univ f)
    linarith

/-! ### Assembling -/

open Classical in
lemma prob_eq (n : ℕ) (p : ℝ) : probability n p =
    ∑ G : Sample n, ∑ H : Sample n,
      (if HasDistortion G H then mass p G * mass p H else 0) := by
  unfold probability
  congr

lemma total2 (p : ℝ) : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H = 1 := by
  rw [← Finset.sum_mul_sum, total, one_mul]

lemma prob_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : probability n p ≤ 1 := by
  classical
  rw [prob_eq, ← total2 (n := n) p]
  apply Finset.sum_le_sum
  intro G _
  apply Finset.sum_le_sum
  intro H _
  split_ifs
  · exact le_refl _
  · exact mul_nonneg (mass_nonneg h0 h1 G) (mass_nonneg h0 h1 H)

lemma perm_term (p : ℝ) (c : Bool) :
    ∑ G : Sample n, ∑ H : Sample n,
      mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), kap c f G H =
    (n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
  calc ∑ G : Sample n, ∑ H : Sample n,
        mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), kap c f G H
      = ∑ G : Sample n, ∑ H : Sample n, ∑ f : Equiv.Perm (Fin n),
          mass p G * mass p H * kap c f G H := by
        simp only [Finset.mul_sum]
    _ = ∑ G : Sample n, ∑ f : Equiv.Perm (Fin n), ∑ H : Sample n,
          mass p G * mass p H * kap c f G H :=
        Finset.sum_congr rfl (fun G _ => Finset.sum_comm)
    _ = ∑ f : Equiv.Perm (Fin n), ∑ G : Sample n, ∑ H : Sample n,
          mass p G * mass p H * kap c f G H := Finset.sum_comm
    _ = ∑ _f : Equiv.Perm (Fin n), (1 - p * (1 - p)) ^ Fintype.card (Edge n) :=
        Finset.sum_congr rfl (fun f _ => kap_val p c f)
    _ = (n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
        simp [Fintype.card_perm]

lemma key {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    1 - probability n p ≤ 2 * ((n : ℝ) * n * (1 - p * p) ^ (n - 2)) +
      2 * ((n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n)) := by
  classical
  have e1 : 1 - probability n p = ∑ G : Sample n, ∑ H : Sample n,
      mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) := by
    have e0 : ∑ G : Sample n, ∑ H : Sample n,
        mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) =
        ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H -
        ∑ G : Sample n, ∑ H : Sample n,
          (if HasDistortion G H then mass p G * mass p H else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro G _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro H _
      split_ifs <;> simp
    rw [e0, total2, prob_eq]
  have e2 : ∑ G : Sample n, ∑ H : Sample n,
      mass p G * mass p H * (if HasDistortion G H then (0:ℝ) else 1) ≤
      ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        (b1 G + b1 H + ∑ f : Equiv.Perm (Fin n), kap true f G H +
          ∑ f : Equiv.Perm (Fin n), kap false f G H) := by
    apply Finset.sum_le_sum
    intro G _
    apply Finset.sum_le_sum
    intro H _
    exact mul_le_mul_of_nonneg_left (ptwise G H)
      (mul_nonneg (mass_nonneg h0 h1 G) (mass_nonneg h0 h1 H))
  have t1 : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * b1 G =
      ∑ G : Sample n, mass p G * b1 G := by
    apply Finset.sum_congr rfl
    intro G _
    rw [← Finset.sum_mul, ← Finset.mul_sum, total]
    ring
  have t2 : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * b1 H =
      ∑ G : Sample n, mass p G * b1 G := by
    simp only [mul_assoc]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, total, one_mul]
  have e3 : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H *
        (b1 G + b1 H + ∑ f : Equiv.Perm (Fin n), kap true f G H +
          ∑ f : Equiv.Perm (Fin n), kap false f G H) =
      ∑ G : Sample n, mass p G * b1 G + ∑ G : Sample n, mass p G * b1 G +
        (n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n) +
        (n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [t1, t2, perm_term p true, perm_term p false]
  have e4 := exp_b1 (n := n) h0 h1
  rw [e1]
  linarith

/-! ### Limits -/

lemma card_edge (n : ℕ) : Fintype.card (Edge n) * 2 = n * (n - 1) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  have h : ∀ b : Fin n, (∑ a : Fin n, if (a, b).1 < (a, b).2 then 1 else 0) = (b : ℕ) := by
    intro b
    rw [← Finset.card_filter]
    have hI : (Finset.univ.filter (fun x : Fin n => x < b)) = Finset.Iio b := by
      ext x; simp
    exact hI ▸ Fin.card_Iio b
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id_mul_two]

lemma lim1 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ) * n * s ^ (n - 2))) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |s| < 1 by rw [abs_of_pos hs0]; exact hs1)
  have h2 : Tendsto (fun n : ℕ => 2 / s ^ 2 * ((n : ℝ) ^ 2 * s ^ n)) atTop (𝓝 0) := by
    simpa using h.const_mul (2 / s ^ 2)
  apply squeeze_zero _ _ h2
  · intro n; positivity
  · intro n
    have hpow : s ^ (n - 2 + 2) ≤ s ^ n :=
      pow_le_pow_of_le_one hs0.le hs1.le (by omega)
    have hs2 : 0 < s ^ 2 := by positivity
    have : s ^ (n - 2) ≤ s ^ n / s ^ 2 := by
      rw [le_div_iff₀ hs2, ← pow_add]; exact hpow
    have hn : (0:ℝ) ≤ (n : ℝ) * n := by positivity
    calc 2 * ((n : ℝ) * n * s ^ (n - 2)) ≤ 2 * ((n : ℝ) * n * (s ^ n / s ^ 2)) := by
          gcongr
      _ = 2 / s ^ 2 * ((n : ℝ) ^ 2 * s ^ n) := by field_simp

lemma lim2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => 2 * ((n.factorial : ℝ) * q ^ Fintype.card (Edge n)))
      atTop (𝓝 0) := by
  set r := Real.sqrt q with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hq0
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos]; simpa using hq1
  have hrq : r ^ 2 = q := Real.sq_sqrt hq0.le
  have ha : Tendsto (fun n : ℕ => (n : ℝ) * r ^ n / r) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).div_const r
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) * r ^ n / r ≤ 1 / 2 :=
    ha.eventually (ge_mem_nhds (by norm_num))
  have hhalf : Tendsto (fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [hev] with n hn
    have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hqc : q ^ Fintype.card (Edge n) = (r ^ (n - 1)) ^ n := by
      rw [← hrq, ← pow_mul, ← pow_mul, mul_comm 2, card_edge, mul_comm]
    have hstep : (n : ℝ) * r ^ (n - 1) = (n : ℝ) * r ^ n / r := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
    have hnn : (0:ℝ) ≤ (n : ℝ) * r ^ (n - 1) := by positivity
    calc 2 * ((n.factorial : ℝ) * q ^ Fintype.card (Edge n))
        ≤ 2 * ((n : ℝ) ^ n * (r ^ (n - 1)) ^ n) := by
          rw [hqc]; gcongr
      _ = 2 * ((n : ℝ) * r ^ (n - 1)) ^ n := by rw [mul_pow]
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
          have : ((n : ℝ) * r ^ (n - 1)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
            pow_le_pow_left₀ hnn (hstep ▸ hn) n
          linarith

theorem main_proof (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => probability n p) atTop (𝓝 1) := by
  have hs0 : 0 < 1 - p * p := by nlinarith
  have hs1 : 1 - p * p < 1 := by nlinarith
  have hq0 : 0 < 1 - p * (1 - p) := by nlinarith
  have hq1 : 1 - p * (1 - p) < 1 := by nlinarith
  have hlow : Tendsto (fun n : ℕ => 1 - (2 * ((n : ℝ) * n * (1 - p * p) ^ (n - 2)) +
      2 * ((n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((lim1 _ hs0 hs1).add (lim2 _ hq0 hq1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have := key hp0.le hp1.le n
    simp only
    linarith
  · intro n
    exact prob_le_one hp0.le hp1.le n

end OMA.Sol142181

theorem OMA.solution : type_of% @OMA.S_mo_142181.main :=
  fun p hp0 hp1 => OMA.Sol142181.main_proof p hp0 hp1
