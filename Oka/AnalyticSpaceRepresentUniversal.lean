module

public import Oka.AnalyticSpaceRepresentSpace

/-! Local representability and descent for open covers imply representability, also for tests by nonreduced complex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}

namespace Cover
variable (c : Cover F) (h : Descent F)

include h in
theorem exists_universal :
    ∃! a : F.Obj c.space, ∀ i, F.pull (c.inclusion i) a = (c.chart i).universal :=
  h c.inclusion c.immersion c.covers_space (fun i => (c.chart i).universal)
    fun _ _ _ _ _ e => (related_of_eq e).eq

variable {c} {v : F.Obj c.space} (e : ∀ i, F.pull (c.inclusion i) v = (c.chart i).universal)
include e

theorem evaluate_universal (p : c.space) : plot v p = p := by
  obtain ⟨i,x,rfl⟩ := c.covers_space p
  exact (evaluate_pull (c.inclusion i) v x).symm.trans
    (congrArg (fun a => evaluate a x) (e i))

theorem base_of_pull {a : F.Obj T} {f : T ⟶ c.space} (z : F.pull f v = a) (t : T) :
    f.base t = plot a t := by
  subst a
  exact (evaluate_universal e _).symm.trans (evaluate_pull f v t).symm

include h in
theorem represents : Represents v := by
  intro T a
  let U := fun i => (c.chart i).region a
  let j := fun i => OpenPart.inclusion (U i)
  have d : ∀ t : T, ∃ i, t ∈ range (j i).base :=
    fun t => ⟨(F.proj a).base t,⟨t,c.covers _⟩,rfl⟩
  have l : ∀ i, OpenImmersion (j i) := fun i => OpenPart.immersion _
  choose w b using fun i => ((c.chart i).lifts a).exists
  obtain ⟨f,k,_⟩ := OpenFamily.glue l d (fun i => w i ≫ c.inclusion i) (by
    intro i r S g u t
    rw [← Category.assoc,← Category.assoc]
    apply eq_of_related
    constructor
    rw [F.comp,F.comp,b,b,← F.comp,← F.comp,t])
  refine ⟨f,h.ext j l d (fun i => ?_),fun g z => OpenFamily.hom_ext l d (fun i => ?_)⟩
  · rw [← F.comp,k,F.comp,e,b]
  obtain ⟨m,t,_⟩ := (c.immersion i).factor (j i ≫ g) (by
    intro x
    change g.base ((j i).base x) ∈ range (c.chart i).base
    rw [base_of_pull e z]
    apply ((c.chart i).range_iff _).mpr
    change foot (evaluate a x.val) ∈ (c.chart i).domain
    rw [foot_evaluate]
    exact x.property)
  rw [← t,k]
  have t' : m = w i := by
    apply (c.chart i).injective
    rw [b,← e,← F.comp,t,F.comp,z]
  rw [t']
end Cover

def represent (h : Descent F) (k : LocallyRepresentable F) : Model F :=
  ⟨_,(k.cover.exists_universal h).exists.choose,
    Cover.represents h (k.cover.exists_universal h).exists.choose_spec⟩

theorem representable (h : Descent F) (k : LocallyRepresentable F) :
    ∃ (T : AnalyticSpace) (v : F.Obj T), Represents v :=
  ⟨_,(represent h k).universal,(represent h k).represents⟩
end Problem
end Oka.Grauert.AnalyticSpace
