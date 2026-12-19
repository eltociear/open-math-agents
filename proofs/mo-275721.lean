import OMAStatements.S_mo_275721
import Mathlib

namespace OMA.P_mo_275721

open OMA.S_mo_275721

variable (D : ChartData)

theorem resComp' {U W V : D.O} (h1 : D.sub U W) (h2 : D.sub W V) (h3 : D.sub U V) (a : D.R V) :
    D.res h1 (D.res h2 a) = D.res h3 a := D.resComp h1 h2 a

theorem pullComp' {U W V : D.O} (h1 : D.sub U W) (h2 : D.sub W V) (h3 : D.sub U V) (s : D.E V) :
    D.pull h1 (D.pull h2 s) = D.pull h3 s := D.pullComp h1 h2 s

theorem natural' (i : D.I) {W V : D.O} (h : D.sub W V) (k : D.sub V (D.chart i))
    (k' : D.sub W (D.chart i)) (x : D.E V) :
    D.res h (D.eval i k x) = D.eval i k' (D.pull h x) := D.natural i h k x

/-- Frame test implies all chart evaluations agree on overlaps. -/
theorem compat (hFT : FrameTest D) (i j : D.I) (W : D.O) (hi : D.sub W (D.chart i))
    (hj : D.sub W (D.chart j)) (y : D.E W) : D.eval i hi y = D.eval j hj y := by
  refine D.spans i W hi (fun y => D.eval i hi y = D.eval j hj y) ?_ ?_ ?_ ?_ y
  · rw [D.evalZero, D.evalZero]
  · intro b
    have e : D.eval i (D.left (D.chart i) j) (D.pull (D.left (D.chart i) j) (D.frame i b)) =
        D.eval j (D.right (D.chart i) j) (D.pull (D.left (D.chart i) j) (D.frame i b)) :=
      hFT i j b
    have m : D.sub W (D.cut (D.chart i) j) := D.both hi hj
    have e2 := congrArg (D.res m) e
    rw [natural' D i m _ hi, natural' D j m _ hj, pullComp' D m _ hi] at e2
    exact e2
  · intro x y hx hy
    rw [D.evalAdd, D.evalAdd, hx, hy]
  · intro a x hx
    rw [D.evalSmul, D.evalSmul, hx]

/-- The local evaluation of x on the k-th piece of V. -/
def loc (V : D.O) (x : D.E V) (k : D.I) : D.R (D.cut V k) :=
  D.eval k (D.right V k) (D.pull (D.left V k) x)

theorem exists_glue (hFT : FrameTest D) (V : D.O) (x : D.E V) :
    ∃ a : D.R V, ∀ k, D.res (D.left V k) a = loc D V x k := by
  apply D.glue V (loc D V x)
  intro i j W hi hj
  unfold loc
  rw [natural' D i hi _ (D.trans hi (D.right V i)), natural' D j hj _ (D.trans hj (D.right V j)),
    pullComp' D hi _ (D.trans hi (D.left V i)), pullComp' D hj _ (D.trans hi (D.left V i))]
  exact compat D hFT i j W _ _ _

noncomputable def glued (hFT : FrameTest D) (V : D.O) (x : D.E V) : D.R V :=
  Classical.choose (exists_glue D hFT V x)

theorem glued_spec (hFT : FrameTest D) (V : D.O) (x : D.E V) (k : D.I) :
    D.res (D.left V k) (glued D hFT V x) = loc D V x k :=
  Classical.choose_spec (exists_glue D hFT V x) k

theorem glued_char (hFT : FrameTest D) (V : D.O) (x : D.E V) (a : D.R V)
    (ha : ∀ k, D.res (D.left V k) a = loc D V x k) : a = glued D hFT V x :=
  D.separated _ _ (fun k => by rw [ha, glued_spec])

theorem extends_glued (hFT : FrameTest D) : ExtendsEval D (glued D hFT) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i V h x
    symm
    apply glued_char
    intro k
    unfold loc
    rw [natural' D i (D.left V k) h (D.trans (D.left V k) h)]
    exact compat D hFT i k _ _ _ _
  · intro W V h x
    apply glued_char
    intro k
    have m : D.sub (D.cut W k) (D.cut V k) := D.both (D.trans (D.left W k) h) (D.right W k)
    rw [resComp' D (D.left W k) h (D.trans m (D.left V k)), ← resComp' D m (D.left V k),
      glued_spec]
    unfold loc
    rw [natural' D k m _ (D.right W k), pullComp' D m _ (D.trans m (D.left V k)),
      pullComp' D (D.left W k) h (D.trans m (D.left V k))]
  · intro V x y
    symm
    apply glued_char
    intro k
    rw [D.resPlus, glued_spec, glued_spec]
    unfold loc
    rw [D.pullAdd, D.evalAdd]
  · intro V a x
    symm
    apply glued_char
    intro k
    rw [D.resMul, glued_spec]
    unfold loc
    rw [D.pullSmul, D.evalSmul]

theorem unique_ext (f g : ∀ V, D.E V → D.R V) (hf : ExtendsEval D f) (hg : ExtendsEval D g) :
    g = f := by
  funext V x
  apply D.separated
  intro k
  rw [hf.2.1, hg.2.1, hf.1 k _ (D.right V k), hg.1 k _ (D.right V k)]

end OMA.P_mo_275721

open OMA.S_mo_275721 OMA.P_mo_275721 in
/-- Frame test + spanning gives agreement of chart evaluations on overlaps; glue the local
evaluations via the sheaf axioms (uniqueness by separation); scaling a preimage of 1 hits every section. -/
theorem OMA.solution : type_of% @OMA.S_mo_275721.main := by
  intro D
  refine ⟨⟨fun hFT => ⟨glued D hFT, extends_glued D hFT, fun g hg =>
      unique_ext D _ g (extends_glued D hFT) hg⟩, ?_⟩, ?_⟩
  · rintro ⟨f, hf, _⟩ i j b
    simp only
    rw [← hf.1 i _ (D.left (D.chart i) j), ← hf.1 j _ (D.right (D.chart i) j)]
  · intro hone f hf V a i
    obtain ⟨x, hx⟩ := hone i (D.cut V i) (D.right V i)
    refine ⟨D.smul (D.res (D.left V i) a) x, ?_⟩
    rw [hf.2.2.2, hf.1 i _ (D.right V i), hx, D.mulOne]
