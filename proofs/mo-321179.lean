import OMAStatements.S_mo_321179
import Mathlib

namespace OMA.P_mo_321179
open OMA.S_mo_321179

section inst
variable (K : BaseField)

lemma K_right_distrib (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm (K.add a b) c, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

instance instZeroK : Zero K.Carrier := ⟨K.zero⟩
instance instAddK : Add K.Carrier := ⟨K.add⟩
instance instNegK : Neg K.Carrier := ⟨K.neg⟩

instance instCommRing : CommRing K.Carrier where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub := fun a b => K.add a (K.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  add := K.add
  zero := K.zero
  neg := K.neg
  mul := K.mul
  one := K.one
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => (K.add_comm _ _).trans (K.zero_add a)
  add_comm := K.add_comm
  neg_add_cancel := fun a => (K.add_comm _ _).trans (K.add_neg a)
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => (K.mul_comm _ _).trans (K.one_mul a)
  zero_mul := K.zero_mul
  mul_zero := fun a => (K.mul_comm _ _).trans (K.zero_mul a)
  left_distrib := K.left_distrib
  right_distrib := K_right_distrib K
  mul_comm := K.mul_comm

instance instNontrivial : Nontrivial K.Carrier := ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩

end inst

variable {K : BaseField}

instance instZeroA (A : GradedAlg K) : Zero A.Carrier := ⟨A.zero⟩
instance instAddA (A : GradedAlg K) : Add A.Carrier := ⟨A.add⟩
instance instNegA (A : GradedAlg K) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : GradedAlg K) : AddCommGroup A.Carrier where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub := fun a b => A.add a (A.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun x => (A.add_comm _ _).trans (A.zero_add x)
  add_comm := A.add_comm
  neg_add_cancel := fun x => (A.add_comm _ _).trans (A.add_neg x)

instance instMod (A : GradedAlg K) : Module K.Carrier A.Carrier where
  smul := A.smul
  one_smul := A.one_smul
  mul_smul := A.mul_smul
  smul_zero := A.smul_zero
  smul_add := A.smul_add
  add_smul := A.add_smul
  zero_smul := A.zero_smul

def projLin (B : GradedAlg K) (n : ℕ) : B.Carrier →ₗ[K.Carrier] B.Carrier where
  toFun := B.proj n
  map_add' := B.proj_add n
  map_smul' := fun c x => B.proj_smul n c x

lemma smul_zero_imp (B : GradedAlg K) (c : K.Carrier) (v : B.Carrier)
    (h : B.smul c v = B.zero) (hv : v ≠ B.zero) : c = K.zero := by
  by_contra hc
  have h2 := congrArg (B.smul (K.inv c)) h
  rw [← B.mul_smul, K.mul_inv_cancel c hc, B.one_smul, B.smul_zero] at h2
  exact hv h2

lemma linComb_eq (A : GradedAlg K) : ∀ (vs : List A.Carrier) (cs : List K.Carrier),
    linComb A (cs.zip vs) = ∑ i : Fin vs.length, cs.getD i K.zero • vs.get i := by
  intro vs
  induction vs with
  | nil =>
    intro cs
    rw [List.zip_nil_right]
    exact (Finset.sum_eq_zero (fun i _ => i.elim0)).symm
  | cons v vs ih =>
    intro cs
    cases cs with
    | nil =>
      rw [List.zip_nil_left]
      show A.zero = _
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [List.getD_nil]
      exact A.zero_smul _
    | cons c cs =>
      rw [List.zip_cons_cons]
      change A.add (A.smul c v) (linComb A (cs.zip vs)) =
        ∑ i : Fin (vs.length + 1), (c :: cs).getD i K.zero • (v :: vs).get i
      rw [Fin.sum_univ_succ, ih cs]
      rfl

lemma linComb_range (A : GradedAlg K) (f : ℕ → A.Carrier) :
    ∀ (n s : ℕ) (cs : List K.Carrier),
      linComb A (cs.zip ((List.range' s n).map f)) =
        ∑ i ∈ Finset.range n, cs.getD i K.zero • f (s + i) := by
  intro n
  induction n with
  | zero =>
    intro s cs
    rw [List.range'_zero, List.map_nil, List.zip_nil_right, Finset.sum_range_zero]
    rfl
  | succ n ih =>
    intro s cs
    rw [List.range'_succ, List.map_cons]
    cases cs with
    | nil =>
      rw [List.zip_nil_left]
      show A.zero = _
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [List.getD_nil]
      exact A.zero_smul _
    | cons c cs =>
      rw [List.zip_cons_cons]
      show c • f s + linComb A (cs.zip ((List.range' (s + 1) n).map f)) = _
      rw [ih (s + 1) cs, Finset.sum_range_succ', add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [List.getD_cons_succ, show s + 1 + i = s + (i + 1) by omega]

lemma linComb_range0 (A : GradedAlg K) (f : ℕ → A.Carrier) (n : ℕ) (cs : List K.Carrier) :
    linComb A (cs.zip ((List.range n).map f)) =
      ∑ i ∈ Finset.range n, cs.getD i K.zero • f i := by
  rw [List.range_eq_range', linComb_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add]

lemma map_linComb {B C : GradedAlg K} (ψ : GradedAlgHom B C) :
    ∀ (ws : List B.Carrier) (cs : List K.Carrier),
      linComb C (cs.zip (ws.map ψ.toFun)) = ψ.toFun (linComb B (cs.zip ws)) := by
  intro ws
  induction ws with
  | nil =>
    intro cs
    rw [List.map_nil, List.zip_nil_right, List.zip_nil_right]
    exact ψ.map_zero.symm
  | cons w ws ih =>
    intro cs
    cases cs with
    | nil =>
      rw [List.zip_nil_left, List.zip_nil_left]
      exact ψ.map_zero.symm
    | cons c cs =>
      rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons]
      show C.add (C.smul c (ψ.toFun w)) (linComb C (cs.zip (ws.map ψ.toFun))) =
        ψ.toFun (B.add (B.smul c w) (linComb B (cs.zip ws)))
      rw [ψ.map_add, ψ.map_smul, ih]

lemma inSpan_mem (A : GradedAlg K) : ∀ (vs : List A.Carrier) (x : A.Carrier),
    InSpan A vs x → x ∈ Submodule.span K.Carrier {v | v ∈ vs} := by
  intro vs
  induction vs with
  | nil =>
    rintro x ⟨cs, hl, rfl⟩
    rw [List.zip_nil_right]
    exact Submodule.zero_mem _
  | cons v vs ih =>
    rintro x ⟨cs, hl, rfl⟩
    cases cs with
    | nil => exact absurd hl (by simp)
    | cons c cs =>
      rw [List.zip_cons_cons]
      show c • v + linComb A (cs.zip vs) ∈ _
      exact Submodule.add_mem _
        (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
        (Submodule.span_mono (fun w hw => List.mem_cons_of_mem _ hw)
          (ih _ ⟨cs, by simpa using hl, rfl⟩))

lemma linIndep_LI (A : GradedAlg K) (vs : List A.Carrier) (h : LinIndep A vs) :
    LinearIndependent K.Carrier (fun i : Fin vs.length => vs.get i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have key := h (List.ofFn g) (by simp) (by
    rw [linComb_eq]
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) hg
    congr 1
    simp) (g i) (by simp [List.mem_ofFn])
  exact key

lemma steinitz (A : GradedAlg K) (vs ws : List A.Carrier) (hind : LinIndep A vs)
    (hspan : ∀ v ∈ vs, InSpan A ws v) : vs.length ≤ ws.length := by
  classical
  have hli := linIndep_LI A vs hind
  have inst : Fintype ↥{v : A.Carrier | v ∈ ws} :=
    Fintype.ofFinset ws.toFinset (fun x => by simp)
  have h := linearIndependent_le_span_aux' _ hli {v | v ∈ ws} (by
    rintro _ ⟨i, rfl⟩
    exact inSpan_mem A ws _ (hspan _ (List.get_mem _ _)))
  rw [Fintype.card_fin, ← Set.toFinset_card] at h
  have e : Set.toFinset {v : A.Carrier | v ∈ ws} = ws.toFinset := by
    ext x; simp
  rw [e] at h
  exact h.trans (List.toFinset_card_le ws)

lemma pow_homog (A : GradedAlg K) (α : A.Carrier) (d : ℕ) (h : A.Homog d α) :
    ∀ k, A.Homog (k * d) (algPow A α k) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact A.homog_one
  | succ k ih =>
    rw [Nat.succ_mul]
    exact A.homog_mul _ _ _ _ ih h

lemma map_pow {A B : GradedAlg K} (φ : GradedAlgHom A B) (α : A.Carrier) :
    ∀ k, φ.toFun (algPow A α k) = algPow B (φ.toFun α) k := by
  intro k
  induction k with
  | zero => exact φ.map_one
  | succ k ih =>
    show φ.toFun (A.mul (algPow A α k) α) = B.mul (algPow B (φ.toFun α) k) (φ.toFun α)
    rw [φ.map_mul, ih]

lemma pow_add' (A : GradedAlg K) (α : A.Carrier) (m : ℕ) :
    ∀ n, algPow A α (m + n) = A.mul (algPow A α m) (algPow A α n) := by
  intro n
  induction n with
  | zero =>
    show algPow A α m = A.mul (algPow A α m) A.one
    rw [A.mul_one]
  | succ n ih =>
    show A.mul (algPow A α (m + n)) α = A.mul (algPow A α m) (A.mul (algPow A α n) α)
    rw [ih, A.mul_assoc]

lemma pow_ge_zero {A B : GradedAlg K} (φ : GradedAlgHom A B) (α : A.Carrier) (d : ℕ)
    (h : φ.toFun (algPow A α d) = B.zero) (k : ℕ) (hk : d ≤ k) :
    φ.toFun (algPow A α k) = B.zero := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add', φ.map_mul, h, B.zero_mul]

lemma powInd {A B : GradedAlg K} (φ : GradedAlgHom A B) (α : A.Carrier) (degα d : ℕ)
    (hdeg : degα > 0) (hα : A.Homog degα α)
    (hne : ∀ k, k < d → φ.toFun (algPow A α k) ≠ B.zero) :
    LinIndep B ((List.range d).map (fun k => φ.toFun (algPow A α k))) := by
  intro cs hlen hz c hc
  rw [linComb_range0] at hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hid : i < d := by
    rw [hlen] at hi
    simpa using hi
  have hp := congrArg (B.proj (i * degα)) hz
  have hsum : B.proj (i * degα)
      (∑ j ∈ Finset.range d, cs.getD j K.zero • φ.toFun (algPow A α j)) =
      ∑ j ∈ Finset.range d, cs.getD j K.zero • B.proj (i * degα) (φ.toFun (algPow A α j)) :=
    (map_sum (projLin B (i * degα)) _ _).trans
      (Finset.sum_congr rfl (fun j _ => B.proj_smul _ _ _))
  rw [hsum, Finset.sum_eq_single i, B.proj_zero,
    B.proj_homog_eq _ _ (φ.map_homog _ _ (pow_homog A α degα hα i)),
    List.getD_eq_getElem _ _ hi] at hp
  · exact smul_zero_imp B _ _ hp (hne i hid)
  · intro j _ hji
    rw [B.proj_homog_ne (j * degα) (i * degα) _
      (φ.map_homog _ _ (pow_homog A α degα hα j))
      (fun e => hji (Nat.eq_of_mul_eq_mul_right hdeg e))]
    exact B.smul_zero _
  · intro h
    exact absurd (Finset.mem_range.2 hid) h

lemma foldl_rep (B : GradedAlg K) (x : B.Carrier) (d : ℕ) :
    ∀ k, (List.replicate k (d, x)).foldl (fun acc p => B.mul acc p.2) B.one = algPow B x k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    rfl

lemma sum_range_ext {M : Type} [AddCommMonoid M] (F : ℕ → M) (n m : ℕ)
    (h1 : ∀ i, n ≤ i → F i = 0) (h2 : ∀ i, m ≤ i → F i = 0) :
    ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range m, F i := by
  have a := Finset.sum_subset (Finset.range_mono (le_max_left n m))
    (fun i _ hi => h1 i (by simpa using hi)) (f := F)
  have b := Finset.sum_subset (Finset.range_mono (le_max_right n m))
    (fun i _ hi => h2 i (by simpa using hi)) (f := F)
  rw [a, b]

lemma getD_map_range (g : ℕ → K.Carrier) (d i : ℕ) (h : i < d) :
    ((List.range d).map g).getD i K.zero = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

lemma part1 {A B : GradedAlg K} (φ : GradedAlgHom A B)
    (α : A.Carrier) (degα dFR dGiv c b : Nat)
    (hdeg : degα > 0) (hα : A.Homog degα α) (hFR : HasFRIndex φ α dFR) :
    (HasGiventalIndex φ dGiv → dFR ≤ dGiv) ∧
    (HasGiventalIndex φ dGiv → HasBettiSum B b → dGiv ≤ b) ∧
    (HasCupLength B c → dFR ≤ c + 1) ∧
    (IsSinglyGenerated A α → HasGiventalIndex φ dFR) := by
  obtain ⟨hne, hzero⟩ := hFR
  have hind := powInd φ α degα dFR hdeg hα hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ws, hwl, hsp⟩
    have := steinitz B _ ws hind (by
      intro v hv
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv
      exact hsp _ ⟨_, rfl⟩)
    simp only [List.length_map, List.length_range] at this
    omega
  · rintro ⟨⟨vs, hl, himg, hvind⟩, _⟩ ⟨_, ws, hwl, hsp⟩
    have := steinitz B vs ws hvind (fun v _ => hsp v trivial)
    omega
  · rintro ⟨_, hno⟩
    by_contra hlt
    push Not at hlt
    apply hno
    refine ⟨List.replicate (c + 1) (degα, φ.toFun α), by simp, ?_, ?_⟩
    · intro p hp
      rw [List.eq_of_mem_replicate hp]
      exact ⟨hdeg, φ.map_homog _ _ hα⟩
    · rw [foldl_rep, ← map_pow]
      exact hne _ hlt
  · intro hsg
    refine ⟨⟨_, by simp, ?_, hind⟩,
      ⟨(List.range dFR).map (fun k => φ.toFun (algPow A α k)), by simp, ?_⟩⟩
    · intro v hv
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv
      exact ⟨_, rfl⟩
    · rintro y ⟨x, rfl⟩
      obtain ⟨n, cs, hcl, hx⟩ := hsg x
      have hcl' : cs.length = n := by simpa [powerList] using hcl
      refine ⟨(List.range dFR).map (fun i => cs.getD i K.zero), by simp, ?_⟩
      rw [← hx, ← map_linComb φ]
      show linComb B _ = linComb B (cs.zip (((List.range n).map (algPow A α)).map φ.toFun))
      rw [List.map_map, linComb_range0, linComb_range0]
      have e1 : ∑ i ∈ Finset.range dFR,
          ((List.range dFR).map (fun i => cs.getD i K.zero)).getD i K.zero •
            φ.toFun (algPow A α i) =
          ∑ i ∈ Finset.range dFR, cs.getD i K.zero • φ.toFun (algPow A α i) :=
        Finset.sum_congr rfl (fun i hi => by
          rw [getD_map_range _ _ _ (Finset.mem_range.1 hi)])
      rw [e1]
      exact sum_range_ext (fun i => cs.getD i K.zero • φ.toFun (algPow A α i)) dFR n
        (fun i hi => by
          show _ • φ.toFun (algPow A α i) = _
          rw [pow_ge_zero φ α dFR hzero i hi]
          exact B.smul_zero _)
        (fun i hi => by
          show cs.getD i K.zero • φ.toFun (algPow A α i) = _
          rw [List.getD_eq_default _ _ (hcl' ▸ hi)]
          exact B.zero_smul _)

lemma part2 {A BX BY : GradedAlg K}
    (φY : GradedAlgHom A BY) (ψ : GradedAlgHom BY BX)
    (α : A.Carrier) (dX dY gX gY : Nat) :
    (HasFRIndex (ψ.comp φY) α dX → HasFRIndex φY α dY → dX ≤ dY) ∧
    (HasGiventalIndex (ψ.comp φY) gX → HasGiventalIndex φY gY → gX ≤ gY) := by
  constructor
  · rintro ⟨hX, _⟩ ⟨_, hY⟩
    by_contra hlt
    push Not at hlt
    apply hX dY hlt
    show ψ.toFun (φY.toFun (algPow A α dY)) = BX.zero
    rw [hY, ψ.map_zero]
  · rintro ⟨⟨vs, hl, himg, hind⟩, _⟩ ⟨_, ws, hwl, hsp⟩
    have := steinitz BX vs (ws.map ψ.toFun) hind (by
      intro v hv
      obtain ⟨x, hx⟩ := himg v hv
      obtain ⟨cs, hcl, hc⟩ := hsp (φY.toFun x) ⟨x, rfl⟩
      refine ⟨cs, by simpa using hcl, ?_⟩
      rw [map_linComb, hc]
      exact hx)
    simp only [List.length_map] at this
    omega

lemma part3 {A B BU BV : GradedAlg K}
    (φ : GradedAlgHom A B) (rU : GradedAlgHom B BU) (rV : GradedAlgHom B BV)
    (α : A.Carrier) (dX dU dV : Nat)
    (hann : RelativeCupAnnihilation rU rV)
    (hX : HasFRIndex φ α dX)
    (hU : HasFRIndex (rU.comp φ) α dU)
    (hV : HasFRIndex (rV.comp φ) α dV) :
    dX ≤ dU + dV ∧ (dX > dU + 1 → dV ≥ 2) := by
  have key : dX ≤ dU + dV := by
    by_contra hlt
    push Not at hlt
    apply hX.1 (dU + dV) hlt
    rw [pow_add', φ.map_mul]
    exact hann _ _ hU.2 hV.2
  exact ⟨key, fun h => by omega⟩

lemma aLI2 : ∀ a b : Bool, @Eq (Bool × Bool)
    (@id (Bool × Bool) <| linComb (gf2DualAlg 2 (by decide)) ([a, b].zip [(true, false), (false, true)]))
    (false, false) → a = false ∧ b = false := by decide

lemma aSp2 : ∀ x : Bool × Bool, @Eq (Bool × Bool)
    (@id (Bool × Bool) <| linComb (gf2DualAlg 2 (by decide)) ([x.1, x.2].zip [(true, false), (false, true)])) x := by
  decide

lemma aLI1 : ∀ a b : Bool, @Eq (Bool × Bool)
    (@id (Bool × Bool) <| linComb (gf2DualAlg 1 (by decide)) ([a, b].zip [(true, false), (false, true)]))
    (false, false) → a = false ∧ b = false := by decide

lemma aSp1 : ∀ x : Bool × Bool, @Eq (Bool × Bool)
    (@id (Bool × Bool) <| linComb (gf2DualAlg 1 (by decide)) ([x.1, x.2].zip [(true, false), (false, true)])) x := by
  decide

lemma aLIi : ∀ a : Bool, @Eq (Bool × Bool)
    (@id (Bool × Bool) <| linComb (gf2DualAlg 1 (by decide)) ([a].zip [(true, false)]))
    (false, false) → a = false := by decide

lemma aSpi : ∀ c : Bool, @Eq (Bool × Bool)
    (@id (Bool × Bool) <| linComb (gf2DualAlg 1 (by decide)) ([c].zip [(true, false)])) (c, false) := by decide

lemma aLI0 : ∀ a : Bool, @Eq Bool (@id Bool (linComb gf2Deg0Alg ([a].zip [true]))) false → a = false := by
  decide

lemma aSp0 : ∀ x : Bool, @Eq Bool (@id Bool (linComb gf2Deg0Alg ([x].zip [true]))) x := by decide

lemma part4 : HasFRIndex projTwoToOne (false, true, false) 1 ∧
    HasGiventalIndex projTwoToOne 2 := by
  refine ⟨⟨?_, rfl⟩, ⟨⟨[(true, false), (false, true)], rfl, ?_, ?_⟩,
    ⟨[(true, false), (false, true)], le_refl _, ?_⟩⟩⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    show @Ne (Bool × Bool) (true, false) (false, false)
    decide
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨(true, false, false), rfl⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨(false, false, true), rfl⟩
      · cases hv
  · intro cs hlen hz
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
    have h2 := aLI2 a b hz
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h2.1
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h2.2
      · cases hc
  · intro x _
    exact ⟨[(x : Bool × Bool).1, (x : Bool × Bool).2], rfl, aSp2 x⟩

lemma part5 : HasGiventalIndex inclDiskToCircle 1 ∧
     HasCupLength (gf2DualAlg 1 (by decide)) 1 ∧
     HasCupLength gf2Deg0Alg 0 ∧
     HasBettiSum (gf2DualAlg 1 (by decide)) 2 ∧
     HasBettiSum gf2Deg0Alg 1 := by
  refine ⟨⟨⟨[(true, false)], rfl, ?_, ?_⟩, ⟨[(true, false)], le_refl _, ?_⟩⟩,
    ⟨⟨[(1, (false, true))], rfl, ?_, ?_⟩, ?_⟩,
    ⟨⟨[], rfl, ?_, ?_⟩, ?_⟩,
    ⟨⟨[(true, false), (false, true)], rfl, fun _ _ => trivial, ?_⟩,
      ⟨[(true, false), (false, true)], le_refl _, ?_⟩⟩,
    ⟨⟨[true], rfl, fun _ _ => trivial, ?_⟩, ⟨[true], le_refl _, ?_⟩⟩⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨true, rfl⟩
    · cases hv
  · intro cs hlen hz
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
    have h := aLIi a hz
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · cases hc
  · rintro _ ⟨c, rfl⟩
    exact ⟨[c], rfl, aSpi c⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨Nat.one_pos, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · cases hp
  · show @Ne (Bool × Bool) (false, true) (false, false)
    decide
  · rintro ⟨xs, hlen, hpos, hne⟩
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hlen
    have hp := hpos p (by simp)
    have hq := hpos q (by simp)
    apply hne
    obtain ⟨n, x1, x2⟩ := p
    obtain ⟨m, y1, y2⟩ := q
    have e1 : x1 = false := by
      rcases hp.2 with ⟨h0, _⟩ | ⟨_, h⟩ | h
      · exact absurd h0 (Nat.ne_of_gt hp.1)
      · exact h
      · exact congrArg Prod.fst h
    have e2 : y1 = false := by
      rcases hq.2 with ⟨h0, _⟩ | ⟨_, h⟩ | h
      · exact absurd h0 (Nat.ne_of_gt hq.1)
      · exact h
      · exact congrArg Prod.fst h
    subst e1
    subst e2
    cases x2 <;> cases y2 <;> rfl
  · intro p hp
    cases hp
  · show @Ne Bool true false
    decide
  · rintro ⟨xs, hlen, hpos, hne⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hp := hpos p (by simp)
    apply hne
    obtain ⟨n, x⟩ := p
    have e : x = false := by
      rcases hp.2 with h0 | h
      · exact absurd h0 (Nat.ne_of_gt hp.1)
      · exact h
    subst e
    rfl
  · intro cs hlen hz
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
    have h2 := aLI1 a b hz
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h2.1
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h2.2
      · cases hc
  · intro x _
    exact ⟨[(x : Bool × Bool).1, (x : Bool × Bool).2], rfl, aSp1 x⟩
  · intro cs hlen hz
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
    have h := aLI0 a hz
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · cases hc
  · intro x _
    exact ⟨[x], rfl, aSp0 x⟩

end OMA.P_mo_321179

/-- Powers of a positive-degree class with nonzero image are independent (graded projections), independent lists are no longer than spanning lists (Steinitz via Mathlib after installing module instances on the custom structures), and the GF(2) witnesses are checked by `decide`. -/
theorem OMA.solution : type_of% @OMA.S_mo_321179.main :=
  ⟨fun φ α degα dFR dGiv c b hdeg hα hFR =>
      OMA.P_mo_321179.part1 φ α degα dFR dGiv c b hdeg hα hFR,
    fun φY ψ α dX dY gX gY => OMA.P_mo_321179.part2 φY ψ α dX dY gX gY,
    fun φ rU rV α dX dU dV hann hX hU hV =>
      OMA.P_mo_321179.part3 φ rU rV α dX dU dV hann hX hU hV,
    OMA.P_mo_321179.part4, OMA.P_mo_321179.part5⟩
