module

public import Oka.ProjectiveFamilySteinChange
public import Oka.AnalyticSpaceBaseCurveDimension

/-! Exact size of the failure for the actual base change map in the category of analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
open AnalyticSpace ComplexStalk
variable (b : Base) (D : Set Sphere) (hd : D.Finite)

abbrev pointSquare (p : Base) := FibreProduct.canonical project (atPoint p)

abbrev beforeChange (p : Base) := ((BaseChange.pull (atPoint p)).obj (directImage b D 0))

abbrev afterChange (p : Base) := ((image (pullback.snd project (atPoint p)) 0).obj
  ((BaseChange.pull (pullback.fst project (atPoint p))).obj (J b D)))

abbrev specialMap (p : Base) : beforeChange b D p ⟶ afterChange b D p :=
  BaseChange.comparison project (atPoint p) 0 (J b D)

abbrev specialCokernel (p : Base) :=
  G pt.scalars (afterChange b D p) star ⧸ (morph pt.scalars star (specialMap b D p)).range

include hd

theorem comparison_mono (p : Base) : Mono (specialMap b D p) :=
  BaseChange.curve_mono plane (pointSquare p) (J b D) 0 star (supported_J b D)
    (marked b D hd).1 (regular_J b D p)

theorem size_one (p : Base) : Curve.size plane (directImage b D 0) p = 1 := by
  have a := Curve.coherent plane family (J b D) 0 totalAtlas (supported_J b D) (marked b D hd)
  obtain ⟨V,hv,e⟩ := (Curve.free_iff plane a.1 p 1).mp (free_direct b D hd p)
  exact e p hv

theorem before_rank (p : Base) :
    Module.finrank ℂ (G pt.scalars (beforeChange b D p) star) = 1 :=
  (BaseChange.curve_source plane (k := atPoint p) star (directImage b D 0)).trans
    (size_one b D hd p)

theorem after_rank (he : D.Nonempty) (p : Base) :
    Module.finrank ℂ (G pt.scalars (afterChange b D p) star) = if p = b then D.ncard else 1 := by
  refine (BaseChange.curve_target plane (pointSquare p) (J b D) 0 star (supported_J b D)
    (regular_J b D p) (marked b D hd)).trans ?_
  change Curve.size plane (directImage b D 0) p + Curve.defect plane (directImage b D 1) p = _
  rw [size_one b D hd p,jump_size b D hd he p]
  have := (Set.ncard_pos hd).mpr he
  split <;> omega

theorem defect_rank (he : D.Nonempty) (p : Base) :
    Module.finrank ℂ (specialCokernel b D p) = if p = b then D.ncard - 1 else 0 :=
  (BaseChange.curve_cokernel plane (pointSquare p) (J b D) 0 star
    (supported_J b D) (marked b D hd).1 (regular_J b D p)).trans
      (jump_size b D hd he p)
end Oka.Grauert.ProjectiveFamily
