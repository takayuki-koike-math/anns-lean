module

public import ANNSUedaBridge.UnitaryClassFunctor
public import ANNS.ChapterIII.OpenFactorization

/-! # ANNS IV.6.4–5. Restriction of Picard and flat classes to an open subspace. -/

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
abbrev Pic (R : LocRingSpC) := Descent.Pic R.space.toRingedSpace
abbrev pull (f : T ⟶ R) := FramePullback.picMap (under f)

theorem pull_comp (f : S ⟶ T) (g : T ⟶ R) (p : Pic R) :
    pull (f ≫ g) p = pull f (pull g p) :=
  FramePullback.picMap_comp (under f) (under g) p

theorem pull_id (p : Pic R) : pull (𝟙 R) p = p := FramePullback.picMap_id p

def core (f : T ⟶ R) (h : range f.val.base ⊆ (U : Set R.space)) : T ⟶ R.restrict U :=
  OpenLift.factor (R.inclusion U) f (by rw [OpenLift.incl_range]; exact h)

theorem core_comp (f : T ⟶ R) (h : range f.val.base ⊆ (U : Set R.space)) :
    core f h ≫ R.inclusion U = f :=
  OpenLift.factor_comp _ _ _

theorem core_apply (f : T ⟶ R) (h : range f.val.base ⊆ (U : Set R.space)) (x : T.space) :
    ((core f h).val.base x).val = f.val.base x :=
  congrArg (fun g : T ⟶ R => g.val.base x) (core_comp f h)

def nest (i : U ≤ V) : R.restrict U ⟶ R.restrict V :=
  core (R.inclusion U) (by rw [OpenLift.incl_range]; exact i)

theorem nest_comp (i : U ≤ V) :
    nest i ≫ R.inclusion V = R.inclusion U := core_comp _ _

theorem nest_apply (i : U ≤ V) (x : U) :
    (nest i).val.base x = (⟨x.val,i x.property⟩ : V) :=
  Subtype.ext (core_apply (U:=V) (R.inclusion U) (by rw [OpenLift.incl_range];exact i) x)

theorem nest_trans (i : U ≤ V) (j : V ≤ W) :
    nest i ≫ nest j = nest (i.trans j) := by
  let := OpenLift.mono (R.inclusion W)
  rw [← cancel_mono (R.inclusion W),Category.assoc,nest_comp,nest_comp,nest_comp]

theorem nest_refl (U : Opens R.space) : nest (le_refl U) = 𝟙 (R.restrict U) := by
  let := OpenLift.mono (R.inclusion U)
  rw [← cancel_mono (R.inclusion U),nest_comp,Category.id_comp]

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
