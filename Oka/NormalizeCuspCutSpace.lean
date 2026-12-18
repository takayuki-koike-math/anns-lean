module

public import Oka.NormalizeCuspCut
public import Oka.AnalyticSpaceSameKernel

/-! An explicit dual-number base change supported at the origin of the cusp. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Cuspidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Second FiniteMap AnalyticSpace
attribute [local instance] branchLC
local notation "R" => baseStalk target origin
local notation "S" => imageStalk target origin
local notation "ι" => algebraMap R S

def cut : ClosedIdeal curveSpace :=
  Infinitesimal.supported (X := curveSpace) (x := origin) cutIdeal cut_square

theorem cut_proper : cutIdeal ≠ ⊤ := cut_strict.ne_top

theorem cut_locus : cut.locus = {origin} :=
  Infinitesimal.locus (X := curveSpace) (x := origin) cutIdeal cut_square cut_proper

theorem cut_single : Subsingleton cut.space := by
  constructor
  intro x y
  exact Subtype.ext ((show x.val = origin from cut_locus.le x.property).trans
    (show y.val = origin from cut_locus.le y.property).symm)

def center : cut.space := (⟨origin,cut_locus.ge rfl⟩ : cut.locus)

theorem center_base : cut.inclusion.base center = origin := rfl

theorem center_kernel : RingHom.ker (cut.inclusion.stalkMap center) = cutIdeal :=
  (cut.kernel center).trans (Infinitesimal.at_center (X := curveSpace) (x := origin) cutIdeal)

def centerEquiv : cut.space.LocalRing center ≃+* DualNumber ℂ :=
  SameKernel.equiv _ transverse.cut (cut.immersion.onto center) transverse.cut_onto
    (center_kernel.trans cut_eq)

theorem center_value (r : R) :
    centerEquiv (cut.inclusion.stalkMap center r) = transverse.cut r :=
  SameKernel.apply _ _ _ _ _ _

abbrev normalizationMap : Normalization.space recognized.target ⟶ curveSpace :=
  Normalization.map recognized.target

abbrev pull := cut.inverse normalizationMap
abbrev projection : pull.space ⟶ cut.space := cut.map normalizationMap

theorem cartesian : IsPullback pull.inclusion projection normalizationMap cut.inclusion :=
  cut.isPullback normalizationMap

theorem normalization_proper : IsProperMap normalizationMap.base :=
  Normalization.proper recognized.target

theorem normalization_image : ProperImage.equations normalizationMap origin = ⊥ :=
  Normalization.image_zero recognized.target origin
end Oka.Grauert.Normalize.Cuspidal
