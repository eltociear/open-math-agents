import OMAStatements.S_mo_408562
import Mathlib

noncomputable section

namespace OMA.Sol408562
open OMA.S_mo_408562

def seg (a b s : ℝ) : ℝ × ℝ := ((1 - s) * a + s * b, (1 - s) * a ^ 2 + s * b ^ 2)

def Itv (a b : ℝ) : Set (ℝ × ℝ) := {q | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ seg a b s = q}

lemma seg_line (a b s : ℝ) : (seg a b s).2 = (a + b) * (seg a b s).1 - a * b := by
  simp only [seg]; ring

lemma pair_eq {a b c d : ℝ} (h1 : a + b = c + d) (h2 : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h : (a - c) * (a - d) = 0 := by linear_combination a * h1 - h2
  rcases mul_eq_zero.1 h with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma seg_inj {a b s s' : ℝ} (hab : a ≠ b) (h : seg a b s = seg a b s') : s = s' := by
  have h1 := congrArg Prod.fst h
  simp only [seg] at h1
  have : (s - s') * (b - a) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd (by linarith) hab

lemma seg_ne_left {a b s : ℝ} (hab : a ≠ b) (hs : 0 < s) : (seg a b s).1 ≠ a := by
  simp only [seg]; intro h
  have : s * (b - a) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hab (by linarith)

lemma seg_ne_right {a b s : ℝ} (hab : a ≠ b) (hs : s < 1) : (seg a b s).1 ≠ b := by
  simp only [seg]; intro h
  have : (1 - s) * (a - b) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hab (by linarith)

lemma seg_vertex {a b s v : ℝ} (hab : a ≠ b) (h : seg a b s = (v, v ^ 2)) : v = a ∨ v = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [seg] at h1 h2
  have key : s * (1 - s) * (a - b) ^ 2 = 0 := by
    linear_combination h2 - (v + (1 - s) * a + s * b) * h1
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; linear_combination -h1 + (b - a) * h
    · right; linear_combination -h1 + (a - b) * h
  · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)) hab

lemma line_eq {a b c d s t : ℝ} (h : seg a b s = seg c d t) :
    (a + b) * (seg a b s).1 - a * b = (c + d) * (seg a b s).1 - c * d := by
  have h1 := seg_line a b s
  have h2 := seg_line c d t
  rw [← h] at h2
  linarith

lemma sep {a b c d m s t : ℝ} (ha : a < m) (hb : b < m) (hc : m ≤ c) (hd : m ≤ d)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    (seg a b s).1 < (seg c d t).1 := by
  simp only [seg]
  nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 ha), mul_pos hs0 (sub_pos.2 hb),
    mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hc), mul_nonneg ht0.le (sub_nonneg.2 hd)]

def Lf (q : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((w2 * (z.1 - q.1) - w1 * (z.2 - q.2)) / (u1 * w2 - u2 * w1),
   (u1 * (z.2 - q.2) - u2 * (z.1 - q.1)) / (u1 * w2 - u2 * w1))

def Mf (q : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + z.1 * u1 + z.2 * w1, q.2 + z.1 * u2 + z.2 * w2)

lemma LM {q : ℝ × ℝ} {u1 u2 w1 w2 : ℝ} (hD : u1 * w2 - u2 * w1 ≠ 0) (z : ℝ × ℝ) :
    Lf q u1 u2 w1 w2 (Mf q u1 u2 w1 w2 z) = z := by
  simp only [Lf, Mf]
  generalize hDdef : u1 * w2 - u2 * w1 = D at hD ⊢
  have hinv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  ext
  · simp only [div_eq_mul_inv]
    linear_combination z.1 * hinv + z.1 * D⁻¹ * hDdef
  · simp only [div_eq_mul_inv]
    linear_combination z.2 * hinv + z.2 * D⁻¹ * hDdef

lemma ML {q : ℝ × ℝ} {u1 u2 w1 w2 : ℝ} (hD : u1 * w2 - u2 * w1 ≠ 0) (z : ℝ × ℝ) :
    Mf q u1 u2 w1 w2 (Lf q u1 u2 w1 w2 z) = z := by
  simp only [Lf, Mf]
  generalize hDdef : u1 * w2 - u2 * w1 = D at hD ⊢
  have hinv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  ext
  · simp only [div_eq_mul_inv]
    linear_combination (z.1 - q.1) * hinv + (z.1 - q.1) * D⁻¹ * hDdef
  · simp only [div_eq_mul_inv]
    linear_combination (z.2 - q.2) * hinv + (z.2 - q.2) * D⁻¹ * hDdef

def LH (q : ℝ × ℝ) (u1 u2 w1 w2 : ℝ) (hD : u1 * w2 - u2 * w1 ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := Lf q u1 u2 w1 w2
  invFun := Mf q u1 u2 w1 w2
  left_inv := ML hD
  right_inv := LM hD
  continuous_toFun := by unfold Lf; fun_prop
  continuous_invFun := by unfold Mf; fun_prop

lemma proper {a b c d s0 t0 : ℝ} (hab : a ≠ b) (hcd : c ≠ d) (hk : a + b - c - d ≠ 0)
    (hs0 : 0 < s0) (hs1 : s0 < 1) (ht0 : 0 < t0) (ht1 : t0 < 1)
    (hq : seg c d t0 = seg a b s0) :
    ProperCrossing (Itv a b) (Itv c d) (seg a b s0) := by
  have hD : (b - a) * (d ^ 2 - c ^ 2) - (b ^ 2 - a ^ 2) * (d - c) ≠ 0 := by
    have : (b - a) * (d ^ 2 - c ^ 2) - (b ^ 2 - a ^ 2) * (d - c)
        = (b - a) * (d - c) * (-(a + b - c - d)) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hcd.symm))
      (neg_ne_zero.2 hk)
  have hLa : ∀ s, Lf (seg a b s0) (b - a) (b ^ 2 - a ^ 2) (d - c) (d ^ 2 - c ^ 2) (seg a b s)
      = (s - s0, 0) := by
    intro s
    have : seg a b s = Mf (seg a b s0) (b - a) (b ^ 2 - a ^ 2) (d - c) (d ^ 2 - c ^ 2) (s - s0, 0) := by
      simp only [Mf, seg]; ext <;> ring
    rw [this, LM hD]
  have hLc : ∀ t, Lf (seg a b s0) (b - a) (b ^ 2 - a ^ 2) (d - c) (d ^ 2 - c ^ 2) (seg c d t)
      = (0, t - t0) := by
    intro t
    have : seg c d t = Mf (seg a b s0) (b - a) (b ^ 2 - a ^ 2) (d - c) (d ^ 2 - c ^ 2) (0, t - t0) := by
      rw [← hq]; simp only [Mf, seg]; ext <;> ring
    rw [this, LM hD]
  set δ := min (min s0 (1 - s0)) (min t0 (1 - t0)) with hδ
  have hδpos : 0 < δ := lt_min (lt_min hs0 (by linarith)) (lt_min ht0 (by linarith))
  have hδ1 : δ ≤ s0 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 - s0 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ t0 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 - t0 := (min_le_right _ _).trans (min_le_right _ _)
  set box : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) δ with hbox
  have hbo : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  set L := LH (seg a b s0) (b - a) (b ^ 2 - a ^ 2) (d - c) (d ^ 2 - c ^ 2) hD with hL
  have hLapp : ∀ z, L z = Lf (seg a b s0) (b - a) (b ^ 2 - a ^ 2) (d - c) (d ^ 2 - c ^ 2) z :=
    fun z => rfl
  refine ⟨L.toOpenPartialHomeomorphOfImageEq (L ⁻¹' box) (hbo.preimage L.continuous) box
    (L.image_preimage box), ?_, ?_, ?_, ?_⟩
  · show L (seg a b s0) ∈ box
    rw [hLapp, hLa]
    simp [hbox, hδpos]
  · show L (seg a b s0) = (0, 0)
    rw [hLapp, hLa, sub_self]
  · ext z
    constructor
    · rintro ⟨y, ⟨⟨s, -, -, rfl⟩, hy⟩, rfl⟩
      have hy' : L (seg a b s) ∈ box := hy
      show L (seg a b s) ∈ box ∧ (L (seg a b s)).2 = 0
      rw [hLapp, hLa] at hy' ⊢
      exact ⟨hy', rfl⟩
    · rintro ⟨hz, hz2⟩
      have hz' : z ∈ box := hz
      have hz1 := (Set.mem_prod.1 hz').1
      rw [Set.mem_Ioo] at hz1
      have hval : L (seg a b (s0 + z.1)) = z := by
        rw [hLapp, hLa]; ext
        · simp
        · simp [hz2]
      refine ⟨seg a b (s0 + z.1), ⟨⟨s0 + z.1, by linarith [hz1.1], by linarith [hz1.2], rfl⟩, ?_⟩, ?_⟩
      · show L (seg a b (s0 + z.1)) ∈ box
        rw [hval]; exact hz'
      · show L (seg a b (s0 + z.1)) = z
        exact hval
  · ext z
    constructor
    · rintro ⟨y, ⟨⟨t, -, -, rfl⟩, hy⟩, rfl⟩
      have hy' : L (seg c d t) ∈ box := hy
      show L (seg c d t) ∈ box ∧ (L (seg c d t)).1 = 0
      rw [hLapp, hLc] at hy' ⊢
      exact ⟨hy', rfl⟩
    · rintro ⟨hz, hz2⟩
      have hz' : z ∈ box := hz
      have hz1 := (Set.mem_prod.1 hz').2
      rw [Set.mem_Ioo] at hz1
      have hval : L (seg c d (t0 + z.2)) = z := by
        rw [hLapp, hLc]; ext
        · simp [hz2]
        · simp
      refine ⟨seg c d (t0 + z.2), ⟨⟨t0 + z.2, by linarith [hz1.1], by linarith [hz1.2], rfl⟩, ?_⟩, ?_⟩
      · show L (seg c d (t0 + z.2)) ∈ box
        rw [hval]; exact hz'
      · show L (seg c d (t0 + z.2)) = z
        exact hval

lemma good_chords {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    (Itv a b ∩ Itv c d).Subsingleton ∧
      (∀ p ∈ Itv a b ∩ Itv c d, ProperCrossing (Itv a b) (Itv c d) p) ∧
      ((a = c ∨ a = d ∨ b = c ∨ b = d) → Disjoint (Itv a b) (Itv c d)) := by
  have key : ∀ q, q ∈ Itv a b ∩ Itv c d → a + b - c - d ≠ 0 := by
    rintro q ⟨⟨s, -, -, rfl⟩, ⟨t, -, -, ht⟩⟩ hk
    have hl := line_eq ht.symm
    have h1 : a + b = c + d := by linarith
    have h2 : a * b = c * d := by rw [h1] at hl; linarith
    exact hne (pair_eq h1 h2)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq q' hq'
    have hk := key q hq
    obtain ⟨⟨s, -, -, rfl⟩, ⟨t, -, -, ht⟩⟩ := hq
    obtain ⟨⟨s', -, -, rfl⟩, ⟨t', -, -, ht'⟩⟩ := hq'
    have l1 := line_eq ht.symm
    have l2 := line_eq ht'.symm
    have hx : (seg a b s).1 = (seg a b s').1 := by
      apply mul_left_cancel₀ hk
      linear_combination l1 - l2
    ext
    · exact hx
    · rw [seg_line, seg_line, hx]
  · intro q hq
    have hk := key q hq
    obtain ⟨⟨s, hs0, hs1, rfl⟩, ⟨t, ht0, ht1, ht⟩⟩ := hq
    exact proper hab hcd hk hs0 hs1 ht0 ht1 ht
  · intro hsh
    rw [Set.disjoint_left]
    rintro q ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, ht⟩
    have l := line_eq ht.symm
    have hL := seg_ne_left hab hs0
    have hR := seg_ne_right hab hs1
    rcases hsh with h | h | h | h
    · rw [← h] at l
      have : (b - d) * ((seg a b s).1 - a) = 0 := by linear_combination l
      rcases mul_eq_zero.1 this with h' | h'
      · exact hne (Or.inl ⟨h, by linarith⟩)
      · exact hL (by linarith)
    · rw [← h] at l
      have : (b - c) * ((seg a b s).1 - a) = 0 := by linear_combination l
      rcases mul_eq_zero.1 this with h' | h'
      · exact hne (Or.inr ⟨h, by linarith⟩)
      · exact hL (by linarith)
    · rw [← h] at l
      have : (a - d) * ((seg a b s).1 - b) = 0 := by linear_combination l
      rcases mul_eq_zero.1 this with h' | h'
      · exact hne (Or.inr ⟨by linarith, h⟩)
      · exact hR (by linarith)
    · rw [← h] at l
      have : (a - c) * ((seg a b s).1 - b) = 0 := by linear_combination l
      rcases mul_eq_zero.1 this with h' | h'
      · exact hne (Or.inl ⟨by linarith, h⟩)
      · exact hR (by linarith)

section graph
variable {V : Type*} {G : SimpleGraph V}

def ends (e : G.edgeSet) : V × V := Quot.out e.val

lemma ends_mk (e : G.edgeSet) : s((ends e).1, (ends e).2) = e.val := Quot.out_eq e.val

lemma ends_adj (e : G.edgeSet) : G.Adj (ends e).1 (ends e).2 := by
  rw [← SimpleGraph.mem_edgeSet, ends_mk]; exact e.prop

lemma mem_ends {e : G.edgeSet} {v : V} : v ∈ e.val ↔ v = (ends e).1 ∨ v = (ends e).2 := by
  rw [← ends_mk e, Sym2.mem_iff]

lemma edge_eq {τ : V → ℝ} (hτ : Function.Injective τ) {e f : G.edgeSet}
    (h : (τ (ends e).1 = τ (ends f).1 ∧ τ (ends e).2 = τ (ends f).2) ∨
      (τ (ends e).1 = τ (ends f).2 ∧ τ (ends e).2 = τ (ends f).1)) : e = f := by
  apply Subtype.ext
  rw [← ends_mk e, ← ends_mk f]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hτ h1, hτ h2]
  · rw [hτ h1, hτ h2, Sym2.eq_swap]

def drw (τ : V → ℝ) (hτ : Function.Injective τ) : Drawing G where
  position v := (τ v, τ v ^ 2)
  position_injective x y h := hτ (congrArg Prod.fst h)
  arc e s := seg (τ (ends e).1) (τ (ends e).2) s
  arc_continuous e := by unfold seg; fun_prop
  arc_injective e s s' h := Subtype.ext (seg_inj (hτ.ne (ends_adj e).ne) h)
  endpoints e := by
    have : {v | v ∈ e.val} = {(ends e).1, (ends e).2} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact mem_ends
    rw [this, Set.image_pair]
    simp [seg]
  avoids_other_vertices e v := by
    rintro ⟨s, hs⟩
    rw [mem_ends]
    rcases seg_vertex (hτ.ne (ends_adj e).ne) hs with h | h
    · exact Or.inl (hτ h)
    · exact Or.inr (hτ h)

lemma mem_int (τ : V → ℝ) (hτ : Function.Injective τ) (e : G.edgeSet) (q : ℝ × ℝ) :
    q ∈ edgeInterior (drw (G := G) τ hτ) e ↔ q ∈ Itv (τ (ends e).1) (τ (ends e).2) := by
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨s, h0, h1, rfl⟩
  · rintro ⟨s, h0, h1, rfl⟩
    exact ⟨⟨s, h0.le, h1.le⟩, ⟨h0, h1⟩, rfl⟩

end graph

end OMA.Sol408562

open OMA.S_mo_408562 OMA.Sol408562 in
/-- Put vertices on the parabola (t, t²) with each component of G − S on a consecutive block of
parameters and draw straight chords: chords of a convex curve form a good drawing, and chords
from different blocks have disjoint x-ranges. -/
theorem OMA.solution : type_of% @OMA.S_mo_408562.main := by
  intro V _ G S _ _
  classical
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin V
  let kc : (deleteVertices G S).ConnectedComponent → ℕ := fun C => (eqv (Quot.out C).val : ℕ)
  have kc_inj : Function.Injective kc := by
    intro C D h
    have h1 : Quot.out C = Quot.out D := Subtype.ext (eqv.injective (Fin.ext h))
    rw [← Quot.out_eq C, ← Quot.out_eq D, h1]
  let τ : V → ℝ := fun v => if h : v ∈ S then -(((eqv v : ℕ)) : ℝ) - 1 else
    (((eqv v : ℕ) + n * kc ((deleteVertices G S).connectedComponentMk ⟨v, h⟩) : ℕ) : ℝ)
  have hτS : ∀ v (hv : v ∉ S), τ v =
      (((eqv v : ℕ) + n * kc ((deleteVertices G S).connectedComponentMk ⟨v, hv⟩) : ℕ) : ℝ) :=
    fun v hv => dif_neg hv
  have hτ : Function.Injective τ := by
    intro v w h
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · have h' : τ v = -(((eqv v : ℕ)) : ℝ) - 1 := dif_pos hv
      have h'' : τ w = -(((eqv w : ℕ)) : ℝ) - 1 := dif_pos hw
      have : (((eqv v : ℕ)) : ℝ) = ((eqv w : ℕ) : ℝ) := by linarith
      exact eqv.injective (Fin.ext (by exact_mod_cast this))
    · have h' : τ v = -(((eqv v : ℕ)) : ℝ) - 1 := dif_pos hv
      rw [h', hτS w hw] at h
      have : (0 : ℝ) ≤ ((eqv v : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (((eqv w : ℕ) + n * kc ((deleteVertices G S).connectedComponentMk
        ⟨w, hw⟩) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have h' : τ w = -(((eqv w : ℕ)) : ℝ) - 1 := dif_pos hw
      rw [h', hτS v hv] at h
      have : (0 : ℝ) ≤ ((eqv w : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (((eqv v : ℕ) + n * kc ((deleteVertices G S).connectedComponentMk
        ⟨v, hv⟩) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [hτS v hv, hτS w hw] at h
      have h2 := congrArg (· % n) (Nat.cast_injective h)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (eqv v).isLt,
        Nat.mod_eq_of_lt (eqv w).isLt] at h2
      exact eqv.injective (Fin.ext h2)
  have hcomp : ∀ (C : (deleteVertices G S).ConnectedComponent) (e : G.edgeSet),
      EdgeInComponent e C → ∀ v ∈ e.val,
        (n : ℝ) * kc C ≤ τ v ∧ τ v < (n : ℝ) * kc C + n := by
    intro C e he v hv
    obtain ⟨w, hw, rfl⟩ := he v hv
    have hw' : (deleteVertices G S).connectedComponentMk w = C := hw
    rw [hτS w.val w.prop]
    have : (deleteVertices G S).connectedComponentMk ⟨w.val, w.prop⟩ = C := hw'
    rw [this]
    have hlt : ((eqv w.val : ℕ) : ℝ) < n := by exact_mod_cast (eqv w.val).isLt
    have h0 : (0 : ℝ) ≤ ((eqv w.val : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith
  have hI : ∀ e : G.edgeSet, edgeInterior (drw (G := G) τ hτ) e =
      Itv (τ (ends e).1) (τ (ends e).2) := fun e => Set.ext fun q => mem_int τ hτ e q
  refine ⟨drw τ hτ, ?_, ?_⟩
  · intro e f hef
    dsimp only
    have hab := hτ.ne (ends_adj e).ne
    have hcd := hτ.ne (ends_adj f).ne
    have hne : ¬((τ (ends e).1 = τ (ends f).1 ∧ τ (ends e).2 = τ (ends f).2) ∨
        (τ (ends e).1 = τ (ends f).2 ∧ τ (ends e).2 = τ (ends f).1)) :=
      fun h => hef (edge_eq hτ h)
    rw [hI e, hI f]
    obtain ⟨g1, g2, g3⟩ := good_chords hab hcd hne
    refine ⟨g1, g2, fun ⟨v, hve, hvf⟩ => g3 ?_⟩
    rcases mem_ends.1 hve with h1 | h1 <;> rcases mem_ends.1 hvf with h2 | h2
    · exact Or.inl (by rw [← h1, ← h2])
    · exact Or.inr (Or.inl (by rw [← h1, ← h2]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← h1, ← h2])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h1, ← h2])))
  · intro C D e f hCD he hf
    rw [hI e, hI f, Set.disjoint_left]
    rintro q ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, ht⟩
    have ha := hcomp C e he _ (mem_ends.2 (Or.inl rfl))
    have hb := hcomp C e he _ (mem_ends.2 (Or.inr rfl))
    have hc := hcomp D f hf _ (mem_ends.2 (Or.inl rfl))
    have hd := hcomp D f hf _ (mem_ends.2 (Or.inr rfl))
    have hx := congrArg Prod.fst ht
    rcases Nat.lt_or_gt_of_ne (kc_inj.ne hCD) with hlt | hlt
    · have hm : (n : ℝ) * kc C + n ≤ (n : ℝ) * kc D := by
        have : n * kc C + n ≤ n * kc D := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        exact_mod_cast this
      have := sep (a := τ (ends e).1) (b := τ (ends e).2) (m := (n : ℝ) * kc D) (by linarith [ha.2]) (by linarith [hb.2]) hc.1 hd.1
        hs0 hs1 ht0 ht1
      linarith
    · have hm : (n : ℝ) * kc D + n ≤ (n : ℝ) * kc C := by
        have : n * kc D + n ≤ n * kc C := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        exact_mod_cast this
      have := sep (a := τ (ends f).1) (b := τ (ends f).2) (m := (n : ℝ) * kc C) (by linarith [hc.2]) (by linarith [hd.2]) ha.1 hb.1
        ht0 ht1 hs0 hs1
      linarith
