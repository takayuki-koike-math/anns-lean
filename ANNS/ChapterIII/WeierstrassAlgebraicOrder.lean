module

public import ANNS.ChapterIII.WeierstrassAlgebraicSigns

/-! # Recognizing the order of barycentric coordinates by polynomial equations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X Y E ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → E} {g : Y → ℝ}
    {T : Triangulation X ι} {e : Y → X} {s : Finset ι}

/-- A polynomial relation over the first system of coordinates. Only
nonvanishing of the coefficient vector at each point is required. -/
def RootRelation (f : Y → E) (g : Y → ℝ) : Prop :=
  ∃ a : List (Y → ℝ), (∀ b ∈ a, ∃ c : E → ℝ, (∀ y, AnalyticAt ℝ c (f y)) ∧ b = c ∘ f) ∧
    (∀ x, ∃ b ∈ a, b x ≠ 0) ∧ ∀ x, horner g a x = 0

theorem RootRelation.control (h : RootRelation f g) (hf : Continuous f) (hg : Continuous g) :
    Controls f (fun x y => MatchSign (g x) (g y)) := by
  obtain ⟨a,ha,hn,he⟩ := h
  refine algebraic_signs hg ?_ hn he ?_
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := ha b hb
    exact continuous_iff_continuousAt.mpr fun x => (hc x).continuousAt.comp hf.continuousAt
  intro b hb
  obtain ⟨c,hc,rfl⟩ := ha b hb
  exact Controls.analytic hc

omit [TopologicalSpace Y] in
theorem RootRelation.quotient {a b : E → ℝ} (ha : ∀ y, AnalyticAt ℝ a (f y))
    (hb : ∀ y, AnalyticAt ℝ b (f y)) (hn : ∀ x, b (f x) ≠ 0)
    (he : ∀ x, g x * b (f x) = a (f x)) : RootRelation f g := by
  refine ⟨[(fun z => -a z) ∘ f,b ∘ f],?_,fun x => ⟨b ∘ f,by simp,hn x⟩,?_⟩
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_,fun x => (ha x).neg,rfl⟩
    exact ⟨_,hb,rfl⟩
  intro x
  simp [horner,he]

omit [TopologicalSpace Y] in
theorem RootRelation.square {a : E → ℝ} (ha : ∀ y, AnalyticAt ℝ a (f y))
    (he : ∀ x, g x ^ 2 = a (f x)) : RootRelation f g := by
  refine ⟨[(fun z => -a z) ∘ f,0,1],?_,fun x => ⟨1,by simp,one_ne_zero⟩,?_⟩
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨_,fun x => (ha x).neg,rfl⟩
    · exact ⟨fun _ => 0,fun _ => analyticAt_const,rfl⟩
    exact ⟨fun _ => 1,fun _ => analyticAt_const,rfl⟩
  intro x
  simp [horner,← pow_two,he]

def valueAt (T : Triangulation X ι) (s : Finset ι) (e : Y → X) (i : Option ↥s) (x : Y) : ℝ :=
  Option.elim i 0 (coords T s (e x))

def RootOrders (f : Y → E) (T : Triangulation X ι) (s : Finset ι) (e : Y → X) : Prop :=
  ∀ i j, RootRelation f (fun x => valueAt T s e i x - valueAt T s e j x)

theorem RootOrders.control (h : RootOrders f T s e) (hf : Continuous f) (he : Continuous e)
    (hs : ∀ x, e x ∈ core T s) : Controls f (fun x y => SameOrder T (e x) (e y)) := by
  have hc (i) : Continuous (valueAt T s e i) := by
    cases i with
    | none => exact continuous_const
    | some i =>
      change Continuous (fun y => (T.homeomorph (e y)).val i.val)
      exact (continuous_apply i.val).comp (continuous_subtypeVal.comp (T.homeomorph.continuous.comp he))
  let D (i j) (x) := valueAt T s e i x - valueAt T s e j x
  have hd := Controls.all (Q := fun i x y => ∀ j, MatchSign (D i j x) (D i j y))
    (fun i => Controls.all (Q := fun j x y => MatchSign (D i j x) (D i j y))
      (fun j => (h i j).control hf ((hc i).sub (hc j))))
  refine hd.imp ?_
  intro x y h'
  let j (z) : core T s := ⟨e z,hs z⟩
  refine OrderTests.lift (x := j x) (y := j y)
    ⟨iff_of_true (core_sum T s (j x)) (core_sum T s (j y)),?_,?_⟩
  · intro i
    simpa only [D,valueAt,Option.elim_some,Option.elim_none,sub_zero] using h' (some i) none
  intro l i
  simpa only [D,valueAt,Option.elim_some,sub_neg] using (h' (some l) (some i)).1

end ANNS.ChapterIII.Triangulations.WeierstrassLift
