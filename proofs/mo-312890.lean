import OMAStatements.S_mo_312890
import Mathlib.Tactic

namespace OMA.P_mo_312890

open OMA.S_mo_312890

theorem ab_eq_zero_of_add_self (A : AbGroup) (a : A.G) (h : A.add a a = a) : a = A.zero := by
  have := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at this
  exact this

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_eq_zero_of_add_self
  rw [← f.map_add, A.zero_add]

theorem hom_nsmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.G) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih => simp only [nsmul]; rw [f.map_add, ih]

theorem zn_val (m n : Nat) (a : Fin (m+1)) :
    (nsmul (zmodAbGroup m) n a).val = (n * a.val) % (m+1) := by
  induction n with
  | zero => simp [nsmul, zmodAbGroup]
  | succ n ih =>
    show ((nsmul (zmodAbGroup m) n a).val + a.val) % (m+1) = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

def tn : (ms : List Nat) → Nat → TorsTuple ms → TorsTuple ms
  | ms, 0, _ => torsZero ms
  | ms, n+1, t => torsAdd ms (tn ms n t) t

theorem fg_nsmul (r : Nat) (ms : List Nat) (n : Nat) (x : (fgAbGroup r ms).G) :
    nsmul (fgAbGroup r ms) n x = (fun i => (n:ℤ) * x.1 i, tn ms n x.2) := by
  induction n with
  | zero => exact Prod.ext (funext fun i => by simp [nsmul, fgAbGroup]) rfl
  | succ n ih =>
    show (fgAbGroup r ms).add (nsmul _ n x) x = _
    rw [ih]
    refine Prod.ext (funext fun i => ?_) rfl
    show (n:ℤ) * x.1 i + x.1 i = ((n+1 : ℕ) : ℤ) * x.1 i
    push_cast; ring

theorem tn_cons (m : Nat) (rest : List Nat) (n : Nat) (a : Fin (m+1)) (t : TorsTuple rest) :
    tn (m :: rest) n (a, t) = (nsmul (zmodAbGroup m) n a, tn rest n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show torsAdd (m :: rest) (tn (m::rest) n (a,t)) (a,t) = _
    rw [ih]; rfl

theorem tn_kill (N : Nat) (ms : List Nat) :
    (∀ m ∈ ms, (m+1) ∣ N) → ∀ t, tn ms N t = torsZero ms := by
  induction ms with
  | nil => intro _ _; rfl
  | cons m rest ih =>
    intro hN t
    obtain ⟨a, t⟩ := t
    rw [tn_cons, ih (fun m' hm' => hN m' (by simp [hm'])) t]
    refine Prod.ext (Fin.ext ?_) rfl
    rw [zn_val]
    show _ = 0
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (hN m (by simp)) _)

theorem tors_of_free_zero (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G)
    (h : x.1 = fun _ => 0) : IsTorsion (fgAbGroup r ms) x := by
  refine ⟨(ms.map (· + 1)).prod, ?_, ?_⟩
  · apply Nat.one_le_iff_ne_zero.mpr
    simp [List.prod_eq_zero_iff]
  · rw [fg_nsmul, tn_kill]
    · refine Prod.ext (funext fun i => ?_) rfl
      show _ * x.1 i = 0
      simp [h]
    · intro m hm
      exact List.dvd_prod (List.mem_map.2 ⟨m, hm, rfl⟩)

theorem free_zero_of_tors (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G)
    (h : IsTorsion (fgAbGroup r ms) x) : x.1 = fun _ => 0 := by
  obtain ⟨n, hn, hx⟩ := h
  rw [fg_nsmul] at hx
  funext i
  have h1 : (n:ℤ) * x.1 i = 0 := congrFun (congrArg Prod.fst hx) i
  rcases mul_eq_zero.mp h1 with h2 | h2
  · omega
  · exact h2

theorem tors_subsingleton (ms : List Nat) :
    ¬ HasNontrivialTorsion ms → ∀ s t : TorsTuple ms, s = t := by
  induction ms with
  | nil => intro _ s t; rfl
  | cons m rest ih =>
    intro h s t
    simp only [HasNontrivialTorsion, not_or] at h
    obtain ⟨a, s⟩ := s
    obtain ⟨b, t⟩ := t
    refine Prod.ext (Fin.ext ?_) (ih h.2 s t)
    have := a.isLt
    have := b.isLt
    show a.val = b.val
    omega

theorem exists_ne (ms : List Nat) :
    HasNontrivialTorsion ms → ∃ t : TorsTuple ms, t ≠ torsZero ms := by
  induction ms with
  | nil => intro h; simp [HasNontrivialTorsion] at h
  | cons m rest ih =>
    intro h
    simp only [HasNontrivialTorsion] at h
    by_cases hm : 1 ≤ m
    · refine ⟨(⟨1, by omega⟩, torsZero rest), fun h' => ?_⟩
      have := congrArg (fun z : TorsTuple (m::rest) => z.1.val) h'
      change (1:ℕ) = 0 at this
      omega
    · obtain ⟨t, ht⟩ := ih (h.resolve_left hm)
      exact ⟨(⟨0, by omega⟩, t), fun h' => ht (congrArg Prod.snd h')⟩

theorem kill (m : Nat) (y : (zmodAbGroup m).G) : nsmul (zmodAbGroup m) (m+1) y = (zmodAbGroup m).zero :=
  Fin.ext ((zn_val m _ y).trans (Nat.mul_mod_right _ _))

def seq (m : Nat) :
    ExactModKSeq (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m+1) where
  rho := ⟨fun x => (x, ⟨0, Nat.succ_pos m⟩), fun x y => by
    refine Prod.ext rfl (Fin.ext ?_)
    show 0 = (0+0) % (m+1)
    simp⟩
  beta := ⟨fun c => c.2, fun _ _ => rfl⟩
  ker_rho_eq_kG x := by
    constructor
    · intro h
      refine ⟨x, ?_⟩
      rw [kill]
      exact (congrArg Prod.fst h).symm
    · rintro ⟨y, rfl⟩
      rw [kill]
      rfl
  im_rho_eq_ker_beta c := by
    constructor
    · intro h
      exact ⟨c.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  im_beta_eq_kTors x := ⟨fun _ => ⟨(x, x), rfl⟩, fun _ => kill m x⟩

/-! Q/Z -/

def val (x : QFrac) : ℚ := (x.1 : ℚ) / ((x.2 : ℚ) + 1)

theorem rel_iff (x y : QFrac) : qModZRel x y ↔ ∃ q : ℤ, val x - val y = q := by
  have ha : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  have hb : (y.2 : ℚ) + 1 ≠ 0 := by positivity
  unfold qModZRel val
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h' : ((x.1 * ((y.2+1 : ℕ) : ℤ) - y.1 * ((x.2+1 : ℕ) : ℤ) : ℤ) : ℚ) =
        ((q * (((x.2+1 : ℕ) : ℤ) * ((y.2+1 : ℕ) : ℤ)) : ℤ) : ℚ) := by rw [hq]
    push_cast at h'
    rw [div_sub_div _ _ ha hb, div_eq_iff (mul_ne_zero ha hb)]
    linear_combination h'
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have e1 : (x.1 : ℚ) / ((x.2 : ℚ) + 1) * ((x.2 : ℚ) + 1) = x.1 := div_mul_cancel₀ _ ha
    have e2 : (y.1 : ℚ) / ((y.2 : ℚ) + 1) * ((y.2 : ℚ) + 1) = y.1 := div_mul_cancel₀ _ hb
    have h' : ((x.1 * ((y.2+1 : ℕ) : ℤ) - y.1 * ((x.2+1 : ℕ) : ℤ) : ℤ) : ℚ) =
        ((q * (((x.2+1 : ℕ) : ℤ) * ((y.2+1 : ℕ) : ℤ)) : ℤ) : ℚ) := by
      push_cast
      linear_combination (((x.2 : ℚ) + 1) * ((y.2 : ℚ) + 1)) * hq - ((y.2 : ℚ) + 1) * e1
        + ((x.2 : ℚ) + 1) * e2
    exact_mod_cast h'

theorem val_add (x y : QFrac) : val (qFracAdd x y) = val x + val y := by
  have hN : (x.2+1)*(y.2+1) - 1 + 1 = (x.2+1)*(y.2+1) :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hc : ((((x.2+1)*(y.2+1) - 1 : ℕ) : ℚ) + 1) = ((x.2:ℚ)+1)*((y.2:ℚ)+1) := by
    exact_mod_cast hN
  have ha : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  have hb : (y.2 : ℚ) + 1 ≠ 0 := by positivity
  unfold val qFracAdd
  simp only
  rw [hc]
  push_cast
  field_simp

theorem val_neg (x : QFrac) : val (qFracNeg x) = - val x := by
  simp [val, qFracNeg, neg_div]

theorem rel_add_left (a b1 b2 : QFrac) (h : qModZRel b1 b2) :
    qModZRel (qFracAdd a b1) (qFracAdd a b2) := by
  rw [rel_iff] at *
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by rw [val_add, val_add]; linear_combination hq⟩

theorem rel_add_right (a1 a2 b : QFrac) (h : qModZRel a1 a2) :
    qModZRel (qFracAdd a1 b) (qFracAdd a2 b) := by
  rw [rel_iff] at *
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by rw [val_add, val_add]; linear_combination hq⟩

theorem rel_neg (a b : QFrac) (h : qModZRel a b) : qModZRel (qFracNeg a) (qFracNeg b) := by
  rw [rel_iff] at *
  obtain ⟨q, hq⟩ := h
  exact ⟨-q, by rw [val_neg, val_neg]; push_cast; linear_combination -hq⟩

def qadd : QModZ → QModZ → QModZ := Quot.map₂ qFracAdd rel_add_left rel_add_right

def qneg : QModZ → QModZ := Quot.map qFracNeg rel_neg

theorem mk_eq (x y : QFrac) (h : val x - val y = 0) :
    Quot.mk qModZRel x = Quot.mk qModZRel y :=
  Quot.sound ((rel_iff x y).2 ⟨0, by simpa using h⟩)

def QG : AbGroup where
  G := QModZ
  zero := qModZMk 0 0
  add := qadd
  neg := qneg
  add_assoc a b c := by
    induction a using Quot.ind
    induction b using Quot.ind
    induction c using Quot.ind
    exact mk_eq _ _ (by rw [val_add, val_add, val_add, val_add]; ring)
  zero_add a := by
    induction a using Quot.ind
    exact mk_eq _ _ (by rw [val_add]; simp [val])
  add_left_neg a := by
    induction a using Quot.ind
    exact mk_eq _ _ (by rw [val_add, val_neg]; simp [val])
  add_comm a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    exact mk_eq _ _ (by rw [val_add, val_add]; ring)

theorem isQ : IsQModZGroup QG := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

def frac : QModZ → ℚ :=
  Quot.lift (fun x => Int.fract (val x)) (fun a b h => by
    obtain ⟨q, hq⟩ := (rel_iff a b).1 h
    exact Int.fract_eq_fract.2 ⟨q, hq⟩)

theorem frac_mk (a m : Nat) (h : a < m+1) : frac (qModZMk (a : ℤ) m) = (a:ℚ)/((m:ℚ)+1) := by
  show Int.fract (val ((a:ℤ), m)) = _
  have : val ((a:ℤ), m) = (a:ℚ)/((m:ℚ)+1) := by simp [val]
  rw [this]
  exact Int.fract_eq_self.2 ⟨by positivity, by
    rw [div_lt_one (by positivity)]; exact_mod_cast h⟩

def comp : (ms : List Nat) → TorsTuple ms → Nat → QModZ
  | [], _, _ => qModZMk 0 0
  | m :: _, t, 0 => qModZMk ((t.1.val : ℕ) : ℤ) m
  | _ :: rest, t, j+1 => comp rest t.2 j

theorem comp_add (ms : List Nat) : ∀ (s t : TorsTuple ms) (j : Nat),
    comp ms (torsAdd ms s t) j = qadd (comp ms s j) (comp ms t j) := by
  induction ms with
  | nil =>
    intro s t j
    exact mk_eq _ _ (by rw [val_add]; simp [val])
  | cons m rest ih =>
    intro s t j
    obtain ⟨a, s⟩ := s
    obtain ⟨b, t⟩ := t
    cases j with
    | zero =>
      show qModZMk (((a.val + b.val) % (m+1) : ℕ) : ℤ) m =
        Quot.mk _ (qFracAdd (((a.val : ℕ) : ℤ), m) (((b.val : ℕ) : ℤ), m))
      apply Quot.sound
      rw [rel_iff]
      have hm := Nat.mod_add_div (a.val + b.val) (m+1)
      refine ⟨-(((a.val + b.val) / (m+1) : ℕ) : ℤ), ?_⟩
      rw [val_add]
      simp only [val]
      generalize (a.val + b.val) % (m+1) = A at hm ⊢
      generalize (a.val + b.val) / (m+1) = N at hm ⊢
      have hq : (A:ℚ) + ((m:ℚ)+1) * N = a.val + b.val := by exact_mod_cast hm
      have hpos : (m:ℚ) + 1 ≠ 0 := by positivity
      have hA : (A:ℚ) = a.val + b.val - ((m:ℚ)+1) * N := by linarith
      push_cast
      rw [hA]
      field_simp
      ring
    | succ j => exact ih s t j

theorem comp_zero (ms : List Nat) : ∀ j, comp ms (torsZero ms) j = qModZMk 0 0 := by
  induction ms with
  | nil => intro j; rfl
  | cons m rest ih =>
    intro j
    cases j with
    | zero => exact mk_eq (((0:ℕ):ℤ), m) (0, 0) (by simp [val])
    | succ j => exact ih j

theorem comp_inj (ms : List Nat) : ∀ s t : TorsTuple ms,
    (∀ j, frac (comp ms s j) = frac (comp ms t j)) → s = t := by
  induction ms with
  | nil => intro s t _; rfl
  | cons m rest ih =>
    intro s t h
    obtain ⟨a, s⟩ := s
    obtain ⟨b, t⟩ := t
    refine Prod.ext (Fin.ext ?_) (ih s t fun j => h (j+1))
    have h0 := h 0
    change frac (qModZMk ((a.val : ℕ) : ℤ) m) = frac (qModZMk ((b.val : ℕ) : ℤ) m) at h0
    rw [frac_mk _ _ a.isLt, frac_mk _ _ b.isLt] at h0
    have hpos : (m:ℚ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' hpos] at h0
    exact_mod_cast h0

def eta (r : Nat) (ms : List Nat) (j : Nat) : AbHom (fgAbGroup r ms) QG :=
  ⟨fun x => comp ms x.2 j, fun x y => comp_add ms x.2 y.2 j⟩

end OMA.P_mo_312890

open OMA.S_mo_312890 OMA.P_mo_312890 in
/-- Elementary: torsion lives in the finite part (killed by the product of moduli), explicit split Bockstein sequence, Q/Z built via rational representatives and Int.fract, coordinate η-invariants a ↦ [a/(m+1)], and modular arithmetic for the Adams part. -/
theorem OMA.solution : type_of% @OMA.S_mo_312890.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨QG, isQ, ?_, ?_, ?_⟩, ?_⟩
  · rintro A B ch hB x ⟨n, hn, hx⟩
    apply hB n _ hn
    rw [← hom_nsmul, hx, hom_zero]
  · intro r ms x
    exact ⟨fun h => tors_of_free_zero r ms x h, fun h => free_zero_of_tors r ms x h⟩
  · intro r ms
    constructor
    · intro hinj hnt
      obtain ⟨t, ht⟩ := exists_ne ms hnt
      exact ht (congrArg Prod.snd (hinj ((fun _ => 0), t) ((fun _ => 0), torsZero ms) rfl))
    · intro hnt x y h
      exact Prod.ext h (tors_subsingleton ms hnt _ _)
  · intro G M k E
    exact ⟨fun x h => (E.im_beta_eq_kTors x).1 h, fun x h => (E.ker_rho_eq_kG x).1 h⟩
  · intro m
    exact ⟨seq m⟩
  · intro r ms x hx hne
    have h1 := free_zero_of_tors r ms x hx
    have h2 : x.2 ≠ torsZero ms := fun h => hne (Prod.ext h1 h)
    by_contra hall
    push Not at hall
    apply h2
    apply comp_inj
    intro j
    have := hall (eta r ms j)
    show frac (comp ms x.2 j) = frac (comp ms (torsZero ms) j)
    rw [comp_zero]
    exact congrArg frac this
  · intro r ms x y
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 (comp_inj _ _ _ fun j => congrArg frac (h2 (eta r ms j)))
  · intro m K y
    refine ⟨?_, ?_, rfl, eta 1 [m+1] 0, ?_⟩
    · intro h
      have := congrArg (fun z : (fgAbGroup 1 [m+1]).G => z.2.1.val) h
      change (1:ℕ) = 0 at this
      omega
    · show nsmul (fgAbGroup 1 [m+1]) (m+2) y = (fgAbGroup 1 [m+1]).zero
      rw [fg_nsmul]
      refine Prod.ext (funext fun i => ?_) ?_
      · show ((m+2 : ℕ) : ℤ) * 0 = 0
        simp
      · show tn [m+1] (m+2) (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩, ()) = torsZero [m+1]
        refine (tn_cons (m+1) [] (m+2) ⟨1, by omega⟩ ()).trans ?_
        refine Prod.ext (Fin.ext ?_) rfl
        rw [zn_val]
        show (m+2) * 1 % (m+1+1) = 0
        simp
    · intro h
      have := congrArg frac h
      change frac (qModZMk ((1:ℕ):ℤ) (m+1)) = frac (qModZMk ((0:ℕ):ℤ) 0) at this
      rw [frac_mk 1 (m+1) (by omega), frac_mk 0 0 (by omega)] at this
      have hpos : ((m+1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      simp at this
      linarith
  · intro m k
    constructor
    · intro x hdvd hk
      apply Fin.ext
      refine (zn_val m k x).trans ?_
      obtain ⟨c, hc⟩ := hdvd
      have hk' : k = (m+1)*c + 1 := by omega
      subst hk'
      rw [show ((m+1)*c+1) * x.val = x.val + (m+1)*(c*x.val) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
    · intro x hdvd
      apply Fin.ext
      refine (zn_val m k x).trans ?_
      obtain ⟨c, rfl⟩ := hdvd
      show ((m+1)*c*x.val) % (m+1) = 0
      rw [mul_assoc]
      exact Nat.mul_mod_right _ _
