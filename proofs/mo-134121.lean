import OMAStatements.S_mo_134121

namespace OMA.P_mo_134121
open OMA.S_mo_134121 Filter Topology

variable {n : ℕ}

lemma sum_left (L : ℝ → ℝ → ℝ → ℝ) (A : Edges n) (X Y : Cells n) :
    ∑ e, L (A e) (left X e) (left Y e) = L (A 0) 1 1 + ∑ i, L (A i.succ) (X i) (Y i) := by
  rw [Fin.sum_univ_succ]; simp only [left, Fin.cons_zero, Fin.cons_succ]

lemma sum_right (L : ℝ → ℝ → ℝ → ℝ) (A : Edges n) (X Y : Cells n) :
    ∑ e, L (A e) (right X e) (right Y e) =
      (∑ i, L (A i.castSucc) (X i) (Y i)) + L (A (Fin.last n)) 1 1 := by
  rw [Fin.sum_univ_castSucc]; simp only [right, Fin.snoc_castSucc, Fin.snoc_last]

lemma cum_succ (ρ : Cells n) (i : Fin n) :
    cumulative ρ i.succ = cumulative ρ i.castSucc + ρ i := by
  simp [cumulative, Fin.induction_succ]

lemma sum_centered (A : Edges n) : ∑ e, centered A e = 0 := by
  simp only [centered, mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ((n:ℝ)+1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma left_pos {X : Cells n} (hX : ∀ i, 0 < X i) (e : Fin (n+1)) : 0 < left X e := by
  cases e using Fin.cases with
  | zero => simp [left]
  | succ i => simp [left, hX i]

lemma right_pos {X : Cells n} (hX : ∀ i, 0 < X i) (e : Fin (n+1)) : 0 < right X e := by
  cases e using Fin.lastCases with
  | last => simp [right]
  | cast i => simp [right, hX i]

lemma lm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < lm a b := by
  unfold lm
  split_ifs with h
  · exact ha
  · rcases lt_or_gt_of_ne h with h' | h'
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith [Real.log_lt_log ha h'])
    · exact div_pos (by linarith) (by linarith [Real.log_lt_log hb h'])

lemma lm_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lm a b * (Real.log a - Real.log b) = a - b := by
  unfold lm
  split_ifs with h
  · subst h; ring
  · have : Real.log a - Real.log b ≠ 0 := by
      intro h'; apply h; exact Real.log_injOn_pos ha hb (by linarith)
    exact div_mul_cancel₀ _ this

lemma mob_nonneg {d : ℝ} {X : Cells n} (hd : 0 < d) (hX : ∀ i, 0 < X i) (e : Fin (n+1)) :
    0 ≤ mobility d X e := by
  unfold mobility
  split_ifs
  · exact le_refl _
  · exact mul_nonneg hd.le (lm_pos (left_pos hX e) (right_pos hX e)).le

lemma cost_pos {v a s : ℝ} (hv : 0 < v) (ha : 0 < a) (hs : 0 < s) : 0 < cost v a s := by
  unfold cost; positivity

lemma res_pos {v κ : ℝ} {X S : Cells n} (hv : 0 < v) (hκ : 0 < κ) (hX : ∀ i, 0 < X i)
    (hS : ∀ i, 0 < S i) (e : Fin (n+1)) : 0 < resistance v κ X S e := by
  have h1 := cost_pos hv (left_pos hX e) (left_pos hS e)
  have h2 := cost_pos hv (right_pos hX e) (right_pos hS e)
  unfold resistance; linarith

lemma res_cs {v κ : ℝ} {X S : Cells n} (hv : 0 < v) (hκ : 0 < κ) (hX : ∀ i, 0 < X i)
    (hS : ∀ i, 0 < S i) (i : Fin n) : cost v (X i) (S i) ≤ resistance v κ X S i.castSucc := by
  have h1 := cost_pos hv (left_pos hX i.castSucc) (left_pos hS i.castSucc)
  unfold resistance; simp only [right, Fin.snoc_castSucc]; linarith

lemma res_succ {v κ : ℝ} {X S : Cells n} (hv : 0 < v) (hκ : 0 < κ) (hX : ∀ i, 0 < X i)
    (hS : ∀ i, 0 < S i) (i : Fin n) : cost v (X i) (S i) ≤ resistance v κ X S i.succ := by
  have h1 := cost_pos hv (right_pos hX i.succ) (right_pos hS i.succ)
  unfold resistance; simp only [left, Fin.cons_succ]; linarith

lemma tr_abs (τ w R g : ℝ) (hτ : 0 < τ) (hw : 0 ≤ w) (hR : 0 < R) :
    |transfer τ w R g| * R < 1 := by
  have hk : 0 ≤ τ * w * R := mul_nonneg (mul_nonneg hτ.le hw) hR.le
  have hD : 0 < damping τ w R g := by
    unfold damping; have := mul_nonneg hk (by positivity : (0:ℝ) ≤ 1 + |g|); linarith
  unfold transfer
  rw [abs_div, abs_of_pos hD, abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg hw,
    div_mul_eq_mul_div, div_lt_one hD]
  unfold damping
  nlinarith [abs_nonneg g, mul_nonneg hk (abs_nonneg g)]

lemma loss_eq (τ w R g : ℝ) (hD : damping τ w R g ≠ 0) :
    τ * w * (g / damping τ w R g) ^ 2 =
      transfer τ w R g * g - R * transfer τ w R g ^ 2 * (1 + |g|) := by
  unfold transfer
  unfold damping at hD ⊢
  field_simp
  ring

lemma loss_le (τ w R g : ℝ) (hτ : 0 < τ) (hw : 0 ≤ w) (hR : 0 < R) :
    τ * w * (g / damping τ w R g) ^ 2 ≤ transfer τ w R g * g - R * transfer τ w R g ^ 2 := by
  have hk : 0 ≤ τ * w * R := mul_nonneg (mul_nonneg hτ.le hw) hR.le
  have hD : 0 < damping τ w R g := by
    unfold damping; have := mul_nonneg hk (by positivity : (0:ℝ) ≤ 1 + |g|); linarith
  rw [loss_eq τ w R g hD.ne']
  nlinarith [mul_nonneg (mul_nonneg hR.le (sq_nonneg (transfer τ w R g))) (abs_nonneg g)]

lemma loss_zero_iff (τ w R g : ℝ) (hτ : 0 < τ) :
    τ * w * (g / damping τ w R g) ^ 2 = 0 ↔ transfer τ w R g = 0 := by
  unfold transfer
  rw [mul_div_assoc]
  simp [hτ.ne']

lemma tbound {t R x s v : ℝ} (hx : 0 < x) (hs : 0 < s) (hv : 0 < v) (hR : cost v x s ≤ R)
    (ht : |t| * R < 1) : |t| < x / 4 ∧ v * |t| < s / 4 := by
  have h1 : |t| * cost v x s < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR (abs_nonneg t)) ht
  unfold cost at h1
  have e : |t| * (4 * (1 / x + v / s)) = 4 * |t| / x + 4 * v * |t| / s := by ring
  rw [e] at h1
  have ha : 4 * |t| / x < 1 := by
    have := div_nonneg (by positivity : (0:ℝ) ≤ 4 * v * |t|) hs.le; linarith
  have hb : 4 * v * |t| / s < 1 := by
    have := div_nonneg (by positivity : (0:ℝ) ≤ 4 * |t|) hx.le; linarith
  rw [div_lt_one hx] at ha; rw [div_lt_one hs] at hb
  constructor <;> linarith

lemma flux_zero (τ d v κ : ℝ) (X S : Cells n) (E : Edges n) : flux τ d v κ X S E 0 = 0 := by
  simp [flux, transfer, mobility]

lemma flux_last (τ d v κ : ℝ) (X S : Cells n) (E : Edges n) :
    flux τ d v κ X S E (Fin.last n) = 0 := by
  simp [flux, transfer, mobility]

lemma flux_abs {τ d v κ : ℝ} {X S : Cells n} (hτ : 0 < τ) (hd : 0 < d) (hv : 0 < v)
    (hκ : 0 < κ) (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (E : Edges n) (e : Fin (n+1)) :
    |flux τ d v κ X S E e| * resistance v κ X S e < 1 :=
  tr_abs τ _ _ _ hτ (mob_nonneg hd hX e) (res_pos hv hκ hX hS e)

lemma sum_adv (X : Cells n) (A : Edges n) (h0 : A 0 = 0) (hl : A (Fin.last n) = 0) :
    ∑ i, advance X A i = ∑ i, X i := by
  have h1 := Fin.sum_univ_castSucc A
  have h2 := Fin.sum_univ_succ A
  simp only [advance, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h0] at h2; rw [hl] at h1; linarith

lemma cum_adv (P N : Cells n) (A B : Edges n) (hA : A 0 = 0) (hB : B 0 = 0) :
    ∀ e, cumulative (advance P A - advance N B) e = cumulative (P - N) e - (A e - B e) := by
  intro e
  induction e using Fin.induction with
  | zero => simp [cumulative, hA, hB]
  | succ i ih =>
    rw [cum_succ, cum_succ, ih]
    simp only [advance, Pi.sub_apply]
    ring

lemma ent_key {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropy y - entropy x ≤ (Real.log x + 1) * (y - x) + (y - x) ^ 2 / x := by
  unfold entropy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have h2 : y * (Real.log y - Real.log x) ≤ y * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : y * (y / x - 1) = (y - x) ^ 2 / x + (y - x) := by field_simp; ring
  nlinarith [h2, h3]

lemma cell_ent (p q s v a b a' b' : ℝ) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (hs : s = 1 - v * (p + q)) (hs0 : 0 < s)
    (h1 : 0 < p + (a - b)) (h2 : 0 < q + (a' - b'))
    (h3 : 0 < 1 - v * ((p + (a - b)) + (q + (a' - b')))) :
    entropy (p + (a - b)) + entropy (q + (a' - b')) +
        entropy (1 - v * ((p + (a - b)) + (q + (a' - b')))) / v -
        (entropy p + entropy q + entropy s / v) ≤
      ((cost v p s * b ^ 2 - b * chem p s) + (cost v p s * a ^ 2 + a * chem p s)) +
      ((cost v q s * b' ^ 2 - b' * chem q s) + (cost v q s * a' ^ 2 + a' * chem q s)) := by
  have k1 := ent_key hp h1
  have k2 := ent_key hq h2
  have k3 := ent_key hs0 h3
  have hsu : 1 - v * ((p + (a - b)) + (q + (a' - b'))) - s = -(v * ((a - b) + (a' - b'))) := by
    rw [hs]; ring
  rw [hsu] at k3
  have k3' : entropy (1 - v * ((p + (a - b)) + (q + (a' - b')))) / v - entropy s / v ≤
      -(Real.log s + 1) * ((a - b) + (a' - b')) + v * ((a - b) + (a' - b')) ^ 2 / s := by
    rw [← sub_div, div_le_iff₀ hv]
    calc _ ≤ _ := k3
      _ = _ := by ring
  have hA : (p + (a - b) - p) ^ 2 / p ≤ 4 * (a ^ 2 + b ^ 2) / p :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a + b)]) hp.le
  have hB : (q + (a' - b') - q) ^ 2 / q ≤ 4 * (a' ^ 2 + b' ^ 2) / q :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a' + b')]) hq.le
  have hsq : ((a - b) + (a' - b')) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + a' ^ 2 + b' ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - a'), sq_nonneg (a + b'), sq_nonneg (b + a'),
      sq_nonneg (b - b'), sq_nonneg (a' + b')]
  have hC : v * ((a - b) + (a' - b')) ^ 2 / s ≤ 4 * v * (a ^ 2 + b ^ 2 + a' ^ 2 + b' ^ 2) / s :=
    div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hsq hv.le]) hs0.le
  simp only [cost, chem]
  linear_combination k1 + k2 + k3' + hA + hB + hC

lemma phys_cell (p q s v a b a' b' : ℝ) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hs : s = 1 - v * (p + q))
    (ha : |a| < p / 4 ∧ v * |a| < s / 4) (hb : |b| < p / 4 ∧ v * |b| < s / 4)
    (ha' : |a'| < q / 4 ∧ v * |a'| < s / 4) (hb' : |b'| < q / 4 ∧ v * |b'| < s / 4) :
    0 < p + (a - b) ∧ 0 < q + (a' - b') ∧ 0 < 1 - v * ((p + (a - b)) + (q + (a' - b'))) := by
  have e1 := abs_lt.mp ha.1
  have e2 := abs_lt.mp hb.1
  have e3 := abs_lt.mp ha'.1
  have e4 := abs_lt.mp hb'.1
  have f1 : |v * a| < s / 4 := by rw [abs_mul, abs_of_pos hv]; exact ha.2
  have f2 : |v * b| < s / 4 := by rw [abs_mul, abs_of_pos hv]; exact hb.2
  have f3 : |v * a'| < s / 4 := by rw [abs_mul, abs_of_pos hv]; exact ha'.2
  have f4 : |v * b'| < s / 4 := by rw [abs_mul, abs_of_pos hv]; exact hb'.2
  have g1 := abs_lt.mp f1
  have g2 := abs_lt.mp f2
  have g3 := abs_lt.mp f3
  have g4 := abs_lt.mp f4
  refine ⟨by linarith, by linarith, ?_⟩
  have : 1 - v * ((p + (a - b)) + (q + (a' - b'))) = s - (v * a - v * b + v * a' - v * b') := by
    rw [hs]; ring
  rw [this]; linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2]

lemma species_split (v κ : ℝ) (X S : Cells n) (E A : Edges n) (h0 : A 0 = 0)
    (hl : A (Fin.last n) = 0) :
    (∑ e, (A e * force X S E e - resistance v κ X S e * A e ^ 2)) +
      (∑ i, ((cost v (X i) (S i) * A i.succ ^ 2 - A i.succ * chem (X i) (S i)) +
        (cost v (X i) (S i) * A i.castSucc ^ 2 + A i.castSucc * chem (X i) (S i)))) +
      ∑ e, (κ * A e ^ 2 + A e * E e) = 0 := by
  have hL := sum_left (fun a x s => cost v x s * a ^ 2 - a * chem x s) A X S
  have hR := sum_right (fun a x s => cost v x s * a ^ 2 + a * chem x s) A X S
  rw [h0] at hL; rw [hl] at hR
  have hsplit : ∀ e, A e * force X S E e - resistance v κ X S e * A e ^ 2 =
      -(cost v (left X e) (left S e) * A e ^ 2 - A e * chem (left X e) (left S e)) -
      (cost v (right X e) (right S e) * A e ^ 2 + A e * chem (right X e) (right S e)) -
      (κ * A e ^ 2 + A e * E e) := by
    intro e; simp only [force, resistance]; ring
  rw [Finset.sum_congr rfl (fun e _ => hsplit e)]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib] at hL hR ⊢
  linarith

lemma elec_core (κ U : ℝ) (hκ : 0 < κ) (C C' A B E : Edges n)
    (hEe : ∀ e, E e = U - κ * centered C e)
    (hc : ∀ e, C' e = C e - (A e - B e)) :
    (∑ e, (κ / 2 * (centered C' e) ^ 2 - U * C' e)) -
        ∑ e, (κ / 2 * (centered C e) ^ 2 - U * C e) ≤
      (∑ e, (κ * A e ^ 2 + A e * E e)) + ∑ e, (κ * B e ^ 2 + B e * (-E) e) := by
  have hm' : mean C' = mean C - mean (fun e => A e - B e) := by
    simp only [mean, hc, Finset.sum_sub_distrib, sub_div]
  have hs1 : ∑ e, centered C e = 0 := sum_centered C
  have hs2 : ∑ e, centered (fun e => A e - B e) e = 0 := sum_centered _
  simp only [Pi.neg_apply, hEe]
  simp only [centered] at hs1 hs2 ⊢
  rw [hm']
  generalize mean C = m at *
  generalize mean (fun e => A e - B e) = md at *
  have hs1' : ∑ e, κ * md * (C e - m) = 0 := by rw [← Finset.mul_sum, hs1, mul_zero]
  have hs2' : ∑ e, κ * md * ((A e - B e) - md) = 0 := by rw [← Finset.mul_sum, hs2, mul_zero]
  have h2 : 0 ≤ ∑ e, κ / 2 * (A e + B e) ^ 2 := Finset.sum_nonneg (fun e _ => by positivity)
  have h3 : 0 ≤ ∑ _e : Fin (n+1), κ / 2 * md ^ 2 := Finset.sum_nonneg (fun e _ => by positivity)
  have h1 : ∑ e, ((κ * A e ^ 2 + A e * (U - κ * (C e - m))) +
      (κ * B e ^ 2 + B e * (-(U - κ * (C e - m)))) -
      ((κ / 2 * (C' e - (m - md)) ^ 2 - U * C' e) - (κ / 2 * (C e - m) ^ 2 - U * C e))) =
      ∑ e, (κ / 2 * (A e + B e) ^ 2 + κ / 2 * md ^ 2 + κ * md * ((A e - B e) - md) -
        κ * md * (C e - m)) :=
    Finset.sum_congr rfl (fun e _ => by rw [hc e]; ring)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 ⊢
  linarith

lemma tlim (w R g : ℝ) (hw : 0 ≤ w) (hR : 0 < R) :
    Tendsto (fun τ => transfer τ w R g / τ) (𝓝[>] 0) (𝓝 (w * g)) := by
  have K0 : 0 ≤ w * R * (1 + |g|) := mul_nonneg (mul_nonneg hw hR.le) (by positivity)
  have h1 : Tendsto (fun τ : ℝ => w * g / (1 + τ * (w * R * (1 + |g|)))) (𝓝 0)
      (𝓝 (w * g / (1 + 0 * (w * R * (1 + |g|))))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))
      (by simp)
  rw [zero_mul, add_zero, div_one] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : 0 < τ := hτ
  have hD : 1 + τ * (w * R * (1 + |g|)) ≠ 0 := by
    have := mul_nonneg hτ'.le K0; linarith
  have hD' : 1 + τ * w * R * (1 + |g|) ≠ 0 := by
    have := mul_nonneg hτ'.le K0; intro h; apply hD; linarith
  unfold transfer damping
  field_simp

lemma loss_facts_aux (τ d v κ : ℝ) {X S : Cells n} (hτ : 0 < τ) (hd : 0 < d) (hv : 0 < v)
    (hκ : 0 < κ) (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (E : Edges n) :
    0 ≤ loss τ d v κ X S E ∧ (loss τ d v κ X S E = 0 ↔ flux τ d v κ X S E = 0) ∧
    loss τ d v κ X S E ≤ ∑ e, (flux τ d v κ X S E e * force X S E e -
      resistance v κ X S e * flux τ d v κ X S E e ^ 2) := by
  have hterm : ∀ e, 0 ≤ τ * mobility d X e * (force X S E e /
      damping τ (mobility d X e) (resistance v κ X S e) (force X S E e)) ^ 2 :=
    fun e => mul_nonneg (mul_nonneg hτ.le (mob_nonneg hd hX e)) (sq_nonneg _)
  refine ⟨Finset.sum_nonneg (fun e _ => hterm e), ?_, Finset.sum_le_sum (fun e _ => ?_)⟩
  · unfold loss
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hterm e), funext_iff]
    simp only [Finset.mem_univ, true_implies, Pi.zero_apply]
    exact forall_congr' (fun e => loss_zero_iff τ _ _ _ hτ)
  · exact loss_le τ _ _ _ hτ (mob_nonneg hd hX e) (res_pos hv hκ hX hS e)

lemma part4 (P N : Cells n) (d v κ U τ : ℝ) (E : Edges n) (hd : 0 < d) (hv : 0 < v)
    (hκ : 0 < κ) (hP : ∀ i, 0 < P i) (hN : ∀ i, 0 < N i) (hS : ∀ i, 0 < free v P N i)
    (hτ : 0 < τ) (hEdef : E = field κ U P N) :
    (flux τ d v κ P (free v P N) E 0 = 0 ∧ flux τ d v κ P (free v P N) E (Fin.last n) = 0 ∧
      flux τ d v κ N (free v P N) (-E) 0 = 0 ∧
      flux τ d v κ N (free v P N) (-E) (Fin.last n) = 0) ∧
    physical v (advance P (flux τ d v κ P (free v P N) E))
      (advance N (flux τ d v κ N (free v P N) (-E))) ∧
    (∑ i, advance P (flux τ d v κ P (free v P N) E) i) = ∑ i, P i ∧
    (∑ i, advance N (flux τ d v κ N (free v P N) (-E)) i) = ∑ i, N i ∧
    0 ≤ loss τ d v κ P (free v P N) E + loss τ d v κ N (free v P N) (-E) ∧
    (loss τ d v κ P (free v P N) E + loss τ d v κ N (free v P N) (-E) = 0 ↔
      (flux τ d v κ P (free v P N) E = 0 ∧ flux τ d v κ N (free v P N) (-E) = 0)) ∧
    energy v κ U (advance P (flux τ d v κ P (free v P N) E))
        (advance N (flux τ d v κ N (free v P N) (-E))) +
      (loss τ d v κ P (free v P N) E + loss τ d v κ N (free v P N) (-E)) ≤
      energy v κ U P N := by
  have lP := loss_facts_aux τ d v κ hτ hd hv hκ hP hS E
  have lN := loss_facts_aux τ d v κ hτ hd hv hκ hN hS (-E)
  set A := flux τ d v κ P (free v P N) E with hA
  set B := flux τ d v κ N (free v P N) (-E) with hB
  have hA0 : A 0 = 0 := flux_zero _ _ _ _ _ _ _
  have hAl : A (Fin.last n) = 0 := flux_last _ _ _ _ _ _ _
  have hB0 : B 0 = 0 := flux_zero _ _ _ _ _ _ _
  have hBl : B (Fin.last n) = 0 := flux_last _ _ _ _ _ _ _
  have hphys' : physical v (advance P A) (advance N B) := by
    intro i
    exact phys_cell (P i) (N i) (free v P N i) v (A i.castSucc) (A i.succ) (B i.castSucc)
      (B i.succ) hv (hP i) (hN i) rfl
      (tbound (hP i) (hS i) hv (res_cs hv hκ hP hS i) (flux_abs hτ hd hv hκ hP hS E i.castSucc))
      (tbound (hP i) (hS i) hv (res_succ hv hκ hP hS i) (flux_abs hτ hd hv hκ hP hS E i.succ))
      (tbound (hN i) (hS i) hv (res_cs hv hκ hN hS i)
        (flux_abs hτ hd hv hκ hN hS (-E) i.castSucc))
      (tbound (hN i) (hS i) hv (res_succ hv hκ hN hS i)
        (flux_abs hτ hd hv hκ hN hS (-E) i.succ))
  refine ⟨⟨hA0, hAl, hB0, hBl⟩, hphys', sum_adv _ _ hA0 hAl, sum_adv _ _ hB0 hBl,
    add_nonneg lP.1 lN.1, ?_, ?_⟩
  · rw [add_eq_zero_iff_of_nonneg lP.1 lN.1, lP.2.1, lN.2.1]
  have hcum := cum_adv P N A B hA0 hB0
  have hel : electric κ U (advance P A - advance N B) - electric κ U (P - N) ≤
      (∑ e, (κ * A e ^ 2 + A e * E e)) + ∑ e, (κ * B e ^ 2 + B e * (-E) e) :=
    elec_core κ U hκ (cumulative (P - N)) (cumulative (advance P A - advance N B)) A B E
      (fun e => by rw [hEdef]; rfl) hcum
  have hspA := species_split v κ P (free v P N) E A hA0 hAl
  have hspB := species_split v κ N (free v P N) (-E) B hB0 hBl
  have hlA : loss τ d v κ P (free v P N) E ≤
      ∑ e, (A e * force P (free v P N) E e - resistance v κ P (free v P N) e * A e ^ 2) :=
    lP.2.2
  have hlB : loss τ d v κ N (free v P N) (-E) ≤
      ∑ e, (B e * force N (free v P N) (-E) e - resistance v κ N (free v P N) e * B e ^ 2) :=
    lN.2.2
  have hent : (∑ i, (entropy (advance P A i) + entropy (advance N B i) +
        entropy (free v (advance P A) (advance N B) i) / v)) -
      ∑ i, (entropy (P i) + entropy (N i) + entropy (free v P N i) / v) ≤
      (∑ i, ((cost v (P i) (free v P N i) * A i.succ ^ 2 - A i.succ * chem (P i) (free v P N i)) +
        (cost v (P i) (free v P N i) * A i.castSucc ^ 2 +
          A i.castSucc * chem (P i) (free v P N i)))) +
      (∑ i, ((cost v (N i) (free v P N i) * B i.succ ^ 2 - B i.succ * chem (N i) (free v P N i)) +
        (cost v (N i) (free v P N i) * B i.castSucc ^ 2 +
          B i.castSucc * chem (N i) (free v P N i)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact cell_ent (P i) (N i) (free v P N i) v (A i.castSucc) (A i.succ) (B i.castSucc)
      (B i.succ) (hP i) (hN i) hv rfl (hS i) (hphys' i).1 (hphys' i).2.1 (hphys' i).2.2
  have hE1 : energy v κ U (advance P A) (advance N B) =
      (∑ i, (entropy (advance P A i) + entropy (advance N B i) +
        entropy (free v (advance P A) (advance N B) i) / v)) +
      electric κ U (advance P A - advance N B) := rfl
  have hE0 : energy v κ U P N =
      (∑ i, (entropy (P i) + entropy (N i) + entropy (free v P N i) / v)) +
      electric κ U (P - N) := rfl
  rw [hE1, hE0]
  linarith

end OMA.P_mo_134121

open OMA.P_mo_134121 OMA.S_mo_134121 Filter Topology in
/-- Flux bound |flux|·R < 1 keeps densities/free volume positive; entropy convexity remainders plus the electric quadratic are absorbed by the damping term. -/
theorem OMA.solution : type_of% @OMA.S_mo_134121.main := by
  intro n P N d v κ U hd hv hκ hph
  have hP : ∀ i, 0 < P i := fun i => (hph i).1
  have hN : ∀ i, 0 < N i := fun i => (hph i).2.1
  have hS : ∀ i, 0 < free v P N i := fun i => (hph i).2.2
  intro S E
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ e, (U - κ * centered (cumulative (P - N)) e) = ((n:ℝ) + 1) * U
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_centered]
    simp
  · intro i
    show (U - κ * centered (cumulative (P - N)) i.castSucc) -
      (U - κ * centered (cumulative (P - N)) i.succ) = κ * (P i - N i)
    simp only [centered, cum_succ, Pi.sub_apply]
    ring
  · intro X H hX e he0 hel
    have hw0 : 0 ≤ mobility d X e := mob_nonneg hd hX e
    have hR0 : 0 < resistance v κ X S e := res_pos hv hκ hX hS e
    have hval : mobility d X e * force X S H e = d * ((left X e - right X e) +
        lm (left X e) (right X e) * (Real.log (right S e) - Real.log (left S e) - H e)) := by
      simp only [mobility, he0, hel, or_self, if_false]
      simp only [force, chem]
      rw [← lm_mul_log (left_pos hX e) (right_pos hX e)]
      ring
    rw [← hval]
    exact tlim _ _ _ hw0 hR0
  · intro τ hτ
    exact part4 P N d v κ U τ E hd hv hκ hP hN hS hτ rfl
