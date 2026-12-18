module

public import Oka.ProjectiveFamilyFlat
public import Oka.AnalyticSpaceBasePoint
public import Oka.AnalyticSpaceSteinBase
public import Oka.AnalyticSpaceBaseCanonical

/-! The unmarked projection remains Stein under every base change. The marked ideal gives a sharp pointwise test for the actual comparison. -/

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
open AnalyticSpace
variable (b : Base) (D : Set Sphere) (hd : D.Finite)

variable {W Z : AnalyticSpace} {j : W ⟶ totalSpace} {g : W ⟶ Z} {k : Z ⟶ lineSpace}
variable (sq : IsPullback j g project k)

theorem project_flat (x : totalSpace) : BaseChange.FlatAt project x := flat_line x

theorem thick_flat_at (x : thickSpace b D hd) : BaseChange.FlatAt (thickMap b D hd) x :=
  marked_flat b D hd x

theorem structure_change (q : ℕ) : IsIso (BaseChange.change sq q structureModule) :=
  BaseChange.base_change sq (properSupport_of_proper stein.proper _) totalSpace.coherent q
    (fun _ x _ => structure_flat x) (fun _ => structure_good q _)

include sq in
theorem projection_stable : SteinProjection g :=
  SteinProjection.of_comparison sq stein (structure_change sq 0)

include hd in
theorem higher_change (q : ℕ) : IsIso (BaseChange.change sq (q+1) (J b D)) :=
  BaseChange.base_change sq (supported_J b D) (marked b D hd) (q+1)
    (fun _ x _ => ideal_flat b D x) (fun _ => higher_good b D hd q _)

abbrev atPoint (p : Base) : pt ⟶ lineSpace := pointIn (X := lineSpace) p

include hd

theorem ideal_epi (he : D.Nonempty) (p : Base) :
    Epi (BaseChange.comparison project (atPoint p) 0 (J b D)) ↔ p ≠ b ∨ D.ncard ≤ 1 :=
  (BaseChange.point_epi (FibreProduct.canonical project (atPoint p))
    (supported_J b D) 0).trans (ideal_good_iff b D hd he p)

theorem ideal_iso (he : D.Nonempty) (p : Base) :
    IsIso (BaseChange.comparison project (atPoint p) 0 (J b D)) ↔ p ≠ b ∨ D.ncard ≤ 1 :=
  (BaseChange.point_iso (FibreProduct.canonical project (atPoint p))
    (supported_J b D) 0 (marked b D hd) (fun x _ => ideal_flat b D x)).trans
    (ideal_good_iff b D hd he p)
end Oka.Grauert.ProjectiveFamily
