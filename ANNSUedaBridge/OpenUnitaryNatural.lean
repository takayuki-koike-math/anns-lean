module

public import ANNSUedaBridge.OpenUnitaryRestriction

/-! # ANNS IV.6.4–5. Functoriality on shrinking neighborhoods and on the center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}
open LocRingSpC
attribute [local instance] OpenLift.incl_open
variable {S : LocRingSpC} {U V W : Opens R.space}
abbrev Ph (V : Opens R.space) := Phase (R.restrict V).space.toTopCat
abbrev Class (V : Opens R.space) := Pic (R.restrict V)

variable (f : T ⟶ R)
abbrev base (f : T ⟶ R) : Set R.space := range f.val.base

theorem nest_phase (i : U ≤ V) (a : Ph V) :
    pull (nest i) (FlatLines.I (R.restrict V) a) =
      FlatLines.I (R.restrict U) (restrict (X:=R.space.toTopCat) i a) := by
  have t : (nest i).val.base.hom =
      (along (X:=R.space.toTopCat) (Z:=U) (D:=V) i : C(↥U,↥V)) :=
    ContinuousMap.ext (nest_apply i)
  refine (natural (nest i) a).trans ?_
  exact congrArg (fun g : C(↥U,↥V) => FlatLines.I (R.restrict U)
    (action (X:=TopCat.of V) (Y:=TopCat.of U) Circle g a)) t

variable (e : T.space ≃ₜ base f) (he : ∀ x,(e x).val = f.val.base x)

abbrev fromCenter : Over (X:=R.space.toTopCat) (base f) ≃ Phase T.space.toTopCat :=
  via (Y:=T.space.toTopCat) (X:=TopCat.of (base f)) e

include he in
theorem core_phase (h : base f ⊆ (U : Set R.space)) (a : Ph U) :
    pull (core f h) (FlatLines.I (R.restrict U) a) =
      FlatLines.I T (fromCenter f e (restrict (X:=R.space.toTopCat) h a)) := by
  refine (natural (core f h) a).trans ?_
  let g : C(↥(base f),↥U) := along (X:=R.space.toTopCat) h
  let j : C(T.space,↥(base f)) := ⟨e,e.continuous⟩
  have d : (core f h).val.base.hom = (g.comp j : C(T.space,↥U)) :=
    ContinuousMap.ext fun x => Subtype.ext ((core_apply f h x).trans (he x).symm)
  have b := congrArg (fun k : C(T.space,↥U) =>
    action (X:=TopCat.of U) (Y:=T.space.toTopCat) Circle k a) d
  exact congrArg (FlatLines.I T) (b.trans
    (action_comp (X:=TopCat.of U) (Y:=TopCat.of (base f)) (T:=T.space.toTopCat) g j a).symm)

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
