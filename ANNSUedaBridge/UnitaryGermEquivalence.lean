module

public import ANNSUedaBridge.UnitaryPicardGerms

/-! # ANNS IV.6.4–5. The group of unitary flat germs is isomorphic to the subgroup on the center. -/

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

variable (f : T ⟶ R)
open SpaceBundle
variable {f}

variable {l : Pic T}
open CategoryTheory.Limits
attribute [local instance] preserves

abbrev PhaseRange (T : LocRingSpC) := (FlatLines.I T).range

variable [CompactSpace T.space] [T3Space R.space]

theorem flat_maps (i : Injective f.val.base) :
    Set.MapsTo (onCenter f) (flatGerms f : Set (Germ f)) (PhaseRange T) := by
  intro q h
  obtain ⟨a,_⟩ := flat_iff.mp h
  exact ⟨_,a.restricts i⟩

def flatRestriction (i : Injective f.val.base) : flatGerms f →+ PhaseRange T where
  toFun q := ⟨onCenter f q.val,flat_maps i q.property⟩
  map_zero' := Subtype.ext (map_zero (onCenter f))
  map_add' _ _ := Subtype.ext (map_add (onCenter f) _ _)

theorem flat_surjective (i : Injective f.val.base) : Surjective (flatRestriction i) := by
  intro x
  obtain ⟨a⟩ := lift_exists i x.property
  exact ⟨⟨a.value,a.flat_value⟩,Subtype.ext a.center⟩

variable (h : IsComplexSpace T) (i : Injective f.val.base)
include h i

theorem flat_injective : Injective (flatRestriction i) := by
  intro x y e
  have t : onCenter f x.val = onCenter f y.val := congrArg Subtype.val e
  obtain ⟨a,r⟩ := flat_iff.mp x.property
  have b := flat_iff.mp y.property
  rw [← t] at b
  obtain ⟨c,s⟩ := b
  exact Subtype.ext (r.symm.trans ((Lift.unique_value h i a c).trans s))

def flatEquiv : flatGerms f ≃+ PhaseRange T :=
  AddEquiv.ofBijective (flatRestriction i) ⟨flat_injective h i,flat_surjective i⟩

theorem flatEquiv_apply (x : flatGerms f) :
    (flatEquiv h i x).val = onCenter f x.val := rfl

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
