module

public import ANNSUedaBridge.NeighborhoodPicardEquality

/-! # ANNS IV.6.4–5. The actual subgroup of unitary flat germs and its center restriction. -/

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

namespace Lift
def value (a : Lift f l) : Germ f :=
  germ a.contains (FlatLines.I (R.restrict a.V) a.flat)

theorem center (a : Lift f l) : onCenter f a.value = l :=
  (germ_center _ _).trans a.same

theorem unique_value [CompactSpace T.space] [T3Space R.space]
    (h : IsComplexSpace T) (i : Injective f.val.base) (a b : Lift f l) :
    a.value = b.value :=
  (germ_eq _ _ _ _).mpr (holomorphic h i a b)
end Lift

def flatGerms (f : T ⟶ R) : AddSubgroup (Germ f) where
  carrier := {q | ∃ (U : Opens R.space) (h : base f ⊆ (U : Set R.space)) (a : Ph U),
    germ h (FlatLines.I (R.restrict U) a) = q}
  zero_mem' := ⟨⊤,subset_univ _,0,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨U,h,a,rfl⟩ ⟨V,k,b,rfl⟩
    let i : U ⊓ V ≤ U := inf_le_left
    let j : U ⊓ V ≤ V := inf_le_right
    have c : base f ⊆ ((U ⊓ V : Opens R.space) : Set R.space) := Set.subset_inter h k
    exact ⟨U ⊓ V,c,restrict (X:=R.space.toTopCat) i a + restrict (X:=R.space.toTopCat) j b,by
      rw [map_add,map_add,← nest_phase i a,← nest_phase j b,germ_shrink,germ_shrink]⟩
  neg_mem' := by
    rintro _ ⟨U,h,a,rfl⟩
    exact ⟨U,h,-a,by rw [map_neg,map_neg]⟩

theorem flat_iff {q : Germ f} :
    q ∈ flatGerms f ↔ ∃ a : Lift f (onCenter f q),a.value = q := by
  constructor
  · rintro ⟨U,h,a,rfl⟩
    exact ⟨⟨U,h,a,(germ_center h _).symm⟩,rfl⟩
  rintro ⟨a,e⟩
  exact ⟨a.V,a.contains,a.flat,e⟩

theorem Lift.flat_value (a : Lift f l) : a.value ∈ flatGerms f :=
  ⟨a.V,a.contains,a.flat,rfl⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
