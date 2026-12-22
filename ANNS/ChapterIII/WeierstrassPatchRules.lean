module

public import ANNS.ChapterIII.WeierstrassRule

/-! # Continuous functions given locally by a finite choice of analytic formulas -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Choices (x : E) (f : E → ℝ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (p : E → I) (A : I → E → ℝ),
    Rule x (fun y z => p y = p z) ∧ (∀ i, AnalyticAt ℝ (A i) x) ∧
      ∀ᶠ y in 𝓝 x, f y = A (p y) y

namespace Choices
variable {x : E} {f g : E → ℝ}

theorem single (h : AnalyticAt ℝ f x) : Choices x f :=
  ⟨Unit,inferInstance,fun _ => (),fun _ => f,Rule.trivialRule fun _ _ => rfl,
    fun _ => h,Eventually.of_forall fun _ => rfl⟩

theorem sign (h : Choices x f) : Rule x (fun y z => MatchSign (f y) (f z)) := by
  obtain ⟨I,_,p,A,hp,ha,he⟩ := h
  have hr := Rule.all (P := fun i y z => MatchSign (A i y) (A i z)) (fun i => Rule.sign (ha i))
  refine (hp.and hr).near he ?_
  intro y hy z hz e
  change f y = A (p y) y at hy
  change f z = A (p z) z at hz
  rw [hy,hz,e.1]
  exact e.2 _

theorem combine (hf : Choices x f) (hg : Choices x g) {u : ℝ → ℝ → ℝ}
    (h : ∀ a b : E → ℝ, AnalyticAt ℝ a x → AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun y => u (a y) (b y)) x) : Choices x (fun y => u (f y) (g y)) := by
  obtain ⟨I,_,p,A,hp,ha,he⟩ := hf
  obtain ⟨J,_,q,B,hq,hb,hd⟩ := hg
  refine ⟨I × J,inferInstance,fun y => (p y,q y),fun i y => u (A i.1 y) (B i.2 y),
    (hp.and hq).imp fun _ _ e => Prod.ext e.1 e.2,fun i => h _ _ (ha _) (hb _),?_⟩
  filter_upwards [he,hd] with y hy hz
  exact congrArg₂ u hy hz

theorem select (hu : Choices x f) (hv : Choices x g) (P : E → Prop)
    (hP : Rule x (fun y z => P y ↔ P z)) :
    Choices x (fun y => if P y then f y else g y) := by
  obtain ⟨I,_,p,A,hp,ha,he⟩ := hu
  obtain ⟨J,_,q,B,hq,hb,hd⟩ := hv
  let m (y) : I ⊕ J := if P y then .inl (p y) else .inr (q y)
  refine ⟨I ⊕ J,inferInstance,m,Sum.elim A B,?_,?_,?_⟩
  · refine (hP.and (hp.and hq)).imp ?_
    intro y z e
    simp only [m,e.1,e.2.1,e.2.2]
  · rintro (i|j)
    · exact ha i
    exact hb j
  filter_upwards [he,hd] with y hy hz
  by_cases h : P y <;> simp [m,h,hy,hz]

end Choices

structure Patch (f : E → ℝ) : Prop where
  continuous : Continuous f
  choices : ∀ x, Choices x f

namespace Patch

variable {f g : E → ℝ}

theorem analytic (h : ∀ x, AnalyticAt ℝ f x) : Patch f :=
  ⟨continuous_iff_continuousAt.mpr fun x => (h x).continuousAt,fun x => .single (h x)⟩

theorem const (r : ℝ) : Patch (fun _ : E => r) := analytic fun _ => analyticAt_const

theorem add (hf : Patch f) (hg : Patch g) : Patch (fun x => f x + g x) :=
  ⟨hf.continuous.add hg.continuous,fun x =>
    (hf.choices x).combine (hg.choices x) (u := (· + ·)) fun _ _ a b => a.add b⟩

theorem mul (hf : Patch f) (hg : Patch g) : Patch (fun x => f x * g x) :=
  ⟨hf.continuous.mul hg.continuous,fun x =>
    (hf.choices x).combine (hg.choices x) (u := (· * ·)) fun _ _ a b => a.mul b⟩

theorem sub (hf : Patch f) (hg : Patch g) : Patch (fun x => f x - g x) :=
  ⟨hf.continuous.sub hg.continuous,fun x =>
    (hf.choices x).combine (hg.choices x) (u := (· - ·)) fun _ _ a b => a.sub b⟩

theorem sign (hf : Patch f) (x : E) : Rule x (fun y z => MatchSign (f y) (f z)) :=
  (hf.choices x).sign

theorem le (hf : Patch f) (hg : Patch g) (x : E) :
    Rule x (fun y z => f y ≤ g y ↔ f z ≤ g z) :=
  ((hf.sub hg).sign x).imp fun _ _ h => sub_nonpos.symm.trans (h.2.trans sub_nonpos)

theorem min (hf : Patch f) (hg : Patch g) : Patch (fun y => min (f y) (g y)) := by
  refine ⟨hf.continuous.min hg.continuous,?_⟩
  intro x
  simpa only [min_def] using (hf.choices x).select (hg.choices x) _ (hf.le hg x)

theorem max (hf : Patch f) (hg : Patch g) : Patch (fun y => max (f y) (g y)) := by
  refine ⟨hf.continuous.max hg.continuous,?_⟩
  intro x
  simpa only [max_def] using (hg.choices x).select (hf.choices x) _ (hf.le hg x)

theorem sum {α : Type} (s : Finset α) {f : α → E → ℝ} (h : ∀ i ∈ s, Patch (f i)) :
    Patch (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem localize (hg : Patch g) (h : ∀ x, AnalyticAt ℝ f x ∨ ∀ᶠ y in 𝓝 x, g y = 0) :
    Patch (fun y => f y * g y) := by
  have zero (x) (hx : ∀ᶠ y in 𝓝 x, g y = 0) :
      AnalyticAt ℝ (fun y => f y * g y) x := by
    refine (analyticAt_const (v := (0 : ℝ))).congr ?_
    filter_upwards [hx] with y hy
    simp [hy]
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    rcases h x with ha | hz
    · exact ha.continuousAt.mul hg.continuous.continuousAt
    exact (zero x hz).continuousAt
  intro x
  rcases h x with ha | hz
  · exact (Choices.single ha).combine (hg.choices x) (u := (· * ·)) fun _ _ a b => a.mul b
  exact Choices.single (zero x hz)

end Patch

end ANNS.ChapterIII.Triangulations.WeierstrassLift
