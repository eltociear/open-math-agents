import OMAStatements.S_mo_228427
import Mathlib

namespace OMA.P_mo_228427
open OMA.S_mo_228427

/-! ### Finset form of the pairing and bilinearity -/

theorem sumFin_eq : ∀ {n : ℕ} (f : Fin n → ℤ), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | k + 1, f => by
    rw [sumFin, sumFin_eq, Fin.sum_univ_succ]; rfl

variable {n : ℕ}

theorem inter_def (u v : PicardVec n) :
    inter u v = u.deg * v.deg - ∑ i, u.mult i * v.mult i := by
  unfold inter; rw [sumFin_eq]

theorem inter_comm' (u v : PicardVec n) : inter u v = inter v u := by
  rw [inter_def, inter_def, mul_comm u.deg]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem inter_add_l (u v w : PicardVec n) : inter (addVec u v) w = inter u w + inter v w := by
  simp only [inter_def, addVec, add_mul, Finset.sum_add_distrib]; ring

theorem inter_sub_l (u v w : PicardVec n) : inter (subVec u v) w = inter u w - inter v w := by
  simp only [inter_def, subVec, sub_mul, Finset.sum_sub_distrib]; ring

theorem inter_smul_l (c : ℤ) (u w : PicardVec n) : inter (smulVec c u) w = c * inter u w := by
  simp only [inter_def, smulVec, mul_assoc, ← Finset.mul_sum]; ring

theorem inter_add_r (u v w : PicardVec n) : inter w (addVec u v) = inter w u + inter w v := by
  rw [inter_comm', inter_add_l, inter_comm' u, inter_comm' v]

theorem inter_sub_r (u v w : PicardVec n) : inter w (subVec u v) = inter w u - inter w v := by
  rw [inter_comm', inter_sub_l, inter_comm' u, inter_comm' v]

theorem inter_smul_r (c : ℤ) (u w : PicardVec n) : inter w (smulVec c u) = c * inter w u := by
  rw [inter_comm', inter_smul_l, inter_comm' u]

theorem KK : inter (antiCanon n) (antiCanon n) = 9 - n := by
  simp [inter_def, antiCanon]

theorem lK (l : PicardVec n) : inter l (antiCanon n) = l.deg * 3 - ∑ i, l.mult i := by
  simp [inter_def, antiCanon]

theorem pv_ext {u v : PicardVec n} (h1 : u.deg = v.deg) (h2 : ∀ i, u.mult i = v.mult i) :
    u = v := by
  obtain ⟨d, m⟩ := u
  obtain ⟨d', m'⟩ := v
  simp only at h1 h2
  subst h1
  rw [show m = m' from funext h2]

theorem csF (f : Fin n → ℤ) : (∑ i, f i) * (∑ i, f i) ≤ n * ∑ i, f i * f i := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin, sq] at this
  exact_mod_cast this

/-! ### Part 1 -/

theorem part1 (hn : n ≤ 8) (v : PicardVec n) (hv : inter v (antiCanon n) = 0) :
    inter v v ≤ 0 ∧ (inter v v = 0 ↔ v = zeroVec n) := by
  rw [lK] at hv
  have cs := csF v.mult
  have hQ : 0 ≤ ∑ i, v.mult i * v.mult i := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hnQ : (n : ℤ) * (∑ i, v.mult i * v.mult i) ≤ 8 * ∑ i, v.mult i * v.mult i :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hQ
  have hS : ∑ i, v.mult i = v.deg * 3 := by linarith
  rw [hS] at cs
  rw [inter_def]
  refine ⟨by nlinarith, ⟨fun h0 => ?_, fun h => ?_⟩⟩
  · have hd : v.deg = 0 := by nlinarith
    have hQ0 : ∑ i, v.mult i * v.mult i = 0 := by rw [hd] at h0; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v.mult i))).1 hQ0
    exact pv_ext hd (fun i => by
      have := hall i (Finset.mem_univ _)
      simpa [zeroVec] using this)
  · subst h; simp [zeroVec]

/-! ### Part 2 -/

theorem refl_dot (α v : PicardVec n) (hα : IsRoot α) :
    inter (weylRefl α v) α = - inter v α := by
  unfold weylRefl
  rw [inter_add_l, inter_smul_l, hα.2]; ring

theorem refl_form (α u v : PicardVec n) (hα : IsRoot α) :
    inter (weylRefl α u) (weylRefl α v) = inter u v := by
  unfold weylRefl
  simp only [inter_add_l, inter_add_r, inter_smul_l, inter_smul_r]
  rw [hα.2, inter_comm' α v]
  ring

theorem refl_K (α : PicardVec n) (hα : IsRoot α) : weylRefl α (antiCanon n) = antiCanon n := by
  unfold weylRefl
  rw [inter_comm', hα.1]
  exact pv_ext (by simp [addVec, smulVec]) (fun i => by simp [addVec, smulVec])

theorem part2 (α : PicardVec n) (hα : IsRoot α) :
    (∀ v : PicardVec n, weylRefl α (weylRefl α v) = v) ∧
    (∀ u v : PicardVec n, inter (weylRefl α u) (weylRefl α v) = inter u v) ∧
    weylRefl α (antiCanon n) = antiCanon n ∧
    (∀ β : PicardVec n, IsRoot β → IsRoot (weylRefl α β)) ∧
    (∀ l : PicardVec n, IsExceptional l → IsExceptional (weylRefl α l)) := by
  refine ⟨fun v => ?_, fun u v => refl_form α u v hα, refl_K α hα, fun β hβ => ?_, fun l hl => ?_⟩
  · have h := refl_dot α v hα
    show addVec (weylRefl α v) (smulVec (inter (weylRefl α v) α) α) = v
    rw [h]
    unfold weylRefl
    exact pv_ext (by simp [addVec, smulVec]) (fun i => by simp [addVec, smulVec])
  · refine ⟨?_, ?_⟩
    · rw [← refl_K α hα, refl_form α β _ hα]; exact hβ.1
    · rw [refl_form α β β hα]; exact hβ.2
  · refine ⟨?_, ?_⟩
    · rw [← refl_K α hα, refl_form α l _ hα]; exact hl.1
    · rw [refl_form α l l hα]; exact hl.2

/-! ### Part 3 -/

theorem quad (a b : ℤ) (p q : PicardVec n) :
    inter (addVec (smulVec a p) (smulVec b q)) (addVec (smulVec a p) (smulVec b q)) =
      a * a * inter p p + 2 * a * b * inter p q + b * b * inter q q := by
  simp only [inter_add_l, inter_add_r, inter_smul_l, inter_smul_r]
  rw [inter_comm' q p]
  ring

theorem part3 (hn : n ≤ 8) (l : PicardVec n) (hl : IsExceptional l) :
    inter (projKPerp n l) (antiCanon n) = 0 ∧
    inter (projKPerp n l) (projKPerp n l) = -((9 - (n : ℤ)) * (10 - (n : ℤ))) ∧
    (∀ α : PicardVec n, IsRoot α →
      (9 - (n : ℤ)) * (inter l α * inter l α) ≤ 2 * (10 - (n : ℤ))) := by
  have hK := @KK n
  have h1 : inter (projKPerp n l) (antiCanon n) = 0 := by
    unfold projKPerp
    rw [inter_sub_l, inter_smul_l, inter_smul_l, hl.1, hK]; ring
  have h2 : inter (projKPerp n l) (projKPerp n l) = -((9 - (n : ℤ)) * (10 - (n : ℤ))) := by
    unfold projKPerp
    rw [inter_sub_l, inter_sub_r, inter_sub_r, inter_smul_l, inter_smul_l, inter_smul_l,
      inter_smul_l, inter_smul_r, inter_smul_r, inter_smul_r, inter_smul_r, hl.1, hl.2,
      inter_comm' (antiCanon n) l, hl.1, hK]
    ring
  refine ⟨h1, h2, fun α hα => ?_⟩
  have hpa : inter (projKPerp n l) α = (9 - (n : ℤ)) * inter l α := by
    unfold projKPerp
    rw [inter_sub_l, inter_smul_l, inter_smul_l, inter_comm' (antiCanon n) α, hα.1]; ring
  set π := projKPerp n l
  set w := addVec (smulVec 2 π) (smulVec (inter π α) α)
  have hw : inter w (antiCanon n) = 0 := by
    simp only [w]; rw [inter_add_l, inter_smul_l, inter_smul_l, h1, hα.1]; ring
  have hww := (part1 hn w hw).1
  simp only [w] at hww
  rw [quad, h2, hα.2, hpa] at hww
  have h9 : (0 : ℤ) < 9 - n := by have : (n : ℤ) ≤ 8 := by exact_mod_cast hn
                                  linarith
  have : (9 - (n : ℤ)) * ((9 - (n : ℤ)) * (inter l α * inter l α)) ≤
      (9 - (n : ℤ)) * (2 * (10 - (n : ℤ))) := by nlinarith
  exact le_of_mul_le_mul_left this h9

/-! ### Part 6 -/

theorem consec (a m : ℤ) : 0 ≤ (a - m) * (a - m - 1) := by
  rcases le_or_gt a m with h | h
  · nlinarith
  · nlinarith

theorem part6 (hn : n ≤ 8) (l : PicardVec n) (hl : IsExceptional l) :
    0 ≤ l.deg ∧ l.deg ≤ 6 := by
  have e1 := hl.1; have e2 := hl.2
  rw [lK] at e1
  rw [inter_def] at e2
  have cs := csF l.mult
  set S := ∑ i, l.mult i
  set Q := ∑ i, l.mult i * l.mult i
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hn' : (n : ℤ) ≤ 8 := by exact_mod_cast hn
  have hnQ : (n : ℤ) * Q ≤ 8 * Q := mul_le_mul_of_nonneg_right hn' hQ
  have hA : 0 ≤ Q + S := by
    have : 0 ≤ ∑ i, (l.mult i - (-1)) * (l.mult i - (-1) - 1) :=
      Finset.sum_nonneg (fun i _ => consec _ _)
    have h' : ∑ i, (l.mult i - (-1)) * (l.mult i - (-1) - 1) = Q + S := by
      simp only [Q, S, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hB : 0 ≤ Q - 5 * S + 6 * n := by
    have : 0 ≤ ∑ i, (l.mult i - 2) * (l.mult i - 2 - 1) :=
      Finset.sum_nonneg (fun i _ => consec _ _)
    have h' : ∑ i, (l.mult i - 2) * (l.mult i - 2 - 1) = Q - 5 * S + 6 * n := by
      simp only [Q, S]
      rw [show (6 : ℤ) * n = ∑ _i : Fin n, (6 : ℤ) by simp; ring, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hS : S = l.deg * 3 - 1 := by linarith
  have hQ' : Q = l.deg * l.deg + 1 := by linarith
  rw [hS] at cs hA hB
  rw [hQ'] at cs hA hB hnQ
  have hlo : -1 ≤ l.deg := by nlinarith
  have hhi : l.deg ≤ 7 := by nlinarith
  constructor
  · by_contra h
    have : l.deg = -1 := by omega
    rw [this] at hA; norm_num at hA
  · by_contra h
    have : l.deg = 7 := by omega
    rw [this] at hB; nlinarith

/-! ### Enumeration for part 7 -/

def rng (q : ℤ) : List ℤ := (List.range (2 * q.toNat + 1)).map (fun i => (i : ℤ) - q.toNat)

def enum : ℕ → ℤ → ℤ → List (List ℤ)
  | 0, s, q => if s = 0 ∧ q = 0 then [[]] else []
  | k + 1, s, q => (rng q).flatMap (fun x =>
      if x * x ≤ q ∧ (s - x) * (s - x) ≤ k * (q - x * x) then
        (enum k (s - x) (q - x * x)).map (x :: ·) else [])

def allE (n : ℕ) : List (ℤ × List ℤ) :=
  [0, 1, 2, 3, 4, 5, 6].flatMap (fun d : ℤ =>
    (enum n (3 * d - 1) (d * d + 1)).map (fun v => (d, v)))

def toPic (n : ℕ) (p : ℤ × List ℤ) : PicardVec n := ⟨p.1, fun i => p.2.getD i 0⟩

def fromPic (l : PicardVec n) : ℤ × List ℤ := (l.deg, List.ofFn l.mult)

theorem aux_nonneg (v : List ℤ) (y : ℤ) :
    0 ≤ (v.map (fun x => x * x)).sum - 2 * y * v.sum + v.length * (y * y) := by
  induction v with
  | nil => simp
  | cons x v ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    nlinarith [sq_nonneg (x - y)]

theorem lcs (v : List ℤ) : v.sum * v.sum ≤ v.length * (v.map (fun x => x * x)).sum := by
  induction v with
  | nil => simp
  | cons x v ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    nlinarith [aux_nonneg v x]

theorem mem_rng_iff (x q : ℤ) :
    x ∈ rng q ↔ ∃ i : ℕ, i < 2 * q.toNat + 1 ∧ (i : ℤ) - q.toNat = x := by
  simp [rng]

theorem mem_rng (x q : ℤ) (h : x * x ≤ q) : x ∈ rng q := by
  have hq : 0 ≤ q := le_trans (mul_self_nonneg x) h
  have h1 : x ≤ q := by nlinarith
  have h2 : -q ≤ x := by nlinarith
  have a1 : (((x + q).toNat : ℕ) : ℤ) = x + q := Int.toNat_of_nonneg (by linarith)
  have a2 : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
  rw [mem_rng_iff]
  refine ⟨(x + q).toNat, ?_, ?_⟩
  · have : (((x + q).toNat : ℕ) : ℤ) < 2 * ((q.toNat : ℕ) : ℤ) + 1 := by rw [a1, a2]; linarith
    exact_mod_cast this
  · rw [a1, a2]; ring

theorem complete (v : List ℤ) : v ∈ enum v.length v.sum (v.map (fun x => x * x)).sum := by
  induction v with
  | nil => simp [enum]
  | cons x v ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, enum, List.mem_flatMap]
    have hQ : 0 ≤ (v.map (fun x => x * x)).sum :=
      List.sum_nonneg (fun a ha => by
        simp only [List.mem_map] at ha
        obtain ⟨b, _, rfl⟩ := ha
        exact mul_self_nonneg b)
    refine ⟨x, mem_rng _ _ (by linarith), ?_⟩
    have e1 : x + v.sum - x = v.sum := by ring
    have e2 : x * x + (v.map (fun x => x * x)).sum - x * x = (v.map (fun x => x * x)).sum := by ring
    rw [if_pos, e1, e2]
    · exact List.mem_map.2 ⟨v, ih, rfl⟩
    · rw [e1, e2]; exact ⟨by linarith, lcs v⟩

theorem ofFn_getD (v : List ℤ) (h : v.length = n) :
    List.ofFn (fun i : Fin n => v.getD i 0) = v := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

theorem card_of (n k : ℕ) (hn : n ≤ 8) (hlen : (allE n).length = k) (hnd : (allE n).Nodup)
    (hl : ∀ p ∈ allE n, p.2.length = n)
    (hs : ∀ p ∈ allE n, inter (toPic n p) (antiCanon n) = 1 ∧
      inter (toPic n p) (toPic n p) = -1) :
    HasExceptionalCard n k := by
  refine ⟨(allE n).map (toPic n), ?_, ?_, by simp [hlen]⟩
  · have hm : ((allE n).map (toPic n)).map fromPic = allE n := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (allE n)]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp, fromPic, toPic, id]
      rw [ofFn_getD p.2 (hl p hp)]
    have : (((allE n).map (toPic n)).map fromPic).Nodup := by rw [hm]; exact hnd
    exact List.Nodup.of_map fromPic this
  · intro l
    constructor
    · intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hs p hp
    · intro hl'
      have hd := part6 hn l hl'
      have e1 := hl'.1; have e2 := hl'.2
      rw [lK] at e1
      rw [inter_def] at e2
      set v := List.ofFn l.mult
      have hv := complete v
      have hlen' : v.length = n := List.length_ofFn
      have hsum : v.sum = l.deg * 3 - 1 := by
        simp only [v, List.sum_ofFn]; linarith
      have hsq : (v.map (fun x => x * x)).sum = l.deg * l.deg + 1 := by
        simp only [v, List.map_ofFn, List.sum_ofFn, Function.comp]; linarith
      rw [hlen', hsum, hsq] at hv
      refine List.mem_map.2 ⟨(l.deg, v), ?_, ?_⟩
      · simp only [allE, List.mem_flatMap, List.mem_map]
        refine ⟨l.deg, ?_, v, ?_, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · rw [show 3 * l.deg - 1 = l.deg * 3 - 1 by ring]; exact hv
      · refine pv_ext (u := toPic n (l.deg, v)) (v := l) rfl ?_
        intro i
        show v.getD i 0 = l.mult i
        simp [v, List.getD_eq_getElem?_getD]

end OMA.P_mo_228427

open OMA.P_mo_228427 OMA.S_mo_228427 in
/-- Bilinearity of the pairing plus Cauchy-Schwarz give parts 1-6; the cardinalities come from a
verified-complete enumeration of integer vectors with prescribed sum and sum of squares. -/
theorem OMA.solution : type_of% @OMA.S_mo_228427.main := by
  refine ⟨fun n hn v hv => part1 hn v hv, fun n α hα => part2 α hα,
    fun n hn l hl => part3 hn l hl, ?_, ?_, fun n hn l hl => part6 hn l hl, ?_⟩
  · intro n hn l α hl hα
    have h := (part3 (by omega) l hl).2.2 α hα
    have hn' : (n : ℤ) ≤ 7 := by exact_mod_cast hn
    have h9 : (0 : ℤ) ≤ 9 - n := by linarith
    constructor
    · by_contra hc
      push_neg at hc
      have hx : 4 ≤ inter l α * inter l α := by nlinarith
      have := mul_le_mul_of_nonneg_left hx h9
      linarith
    · by_contra hc
      push_neg at hc
      have hx : 4 ≤ inter l α * inter l α := by nlinarith
      have := mul_le_mul_of_nonneg_left hx h9
      linarith
  · have hK : inter (antiCanon 8) (antiCanon 8) = 1 := by rw [KK]; norm_num
    refine ⟨fun l hl => ?_, fun α hα => ?_, ?_, fun l hl => ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [inter_sub_l, hl.1, hK]; norm_num
      · rw [inter_sub_l, inter_sub_r, inter_sub_r, hl.2, hl.1, inter_comm' (antiCanon 8) l,
          hl.1, hK]; norm_num
      · exact pv_ext (by simp [addVec, subVec, antiCanon]) (fun i => by simp [addVec, subVec])
      · rw [inter_sub_r, hl.2, hl.1]; norm_num
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [inter_add_l, hα.1, hK]; norm_num
      · rw [inter_add_l, inter_add_r, inter_add_r, hα.2, hα.1, inter_comm' (antiCanon 8) α,
          hα.1, hK]; norm_num
      · exact pv_ext (by simp [addVec, subVec, antiCanon]) (fun i => by simp [addVec, subVec])
    · intro h
      have := h.2
      simp [inter_def, zeroVec] at this
    · intro h
      have h2 : inter (subVec l (antiCanon 8)) (subVec l (antiCanon 8)) = -2 := by
        rw [inter_sub_l, inter_sub_r, inter_sub_r, hl.2, hl.1, inter_comm' (antiCanon 8) l,
          hl.1, hK]; norm_num
      rw [h] at h2
      simp [inter_def, zeroVec] at h2
  · refine ⟨card_of 1 1 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 2 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 3 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 4 10 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 5 16 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 6 27 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 7 56 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      card_of 8 240 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
