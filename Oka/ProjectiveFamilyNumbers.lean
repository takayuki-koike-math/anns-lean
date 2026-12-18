module

public import Oka.ProjectiveFamilySpecialDimension
public import Oka.CurveSupportCriterion

/-! All fibre cohomology dimensions, including the jump at the marked fibre. -/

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
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


open Cartan Serre

abbrev H (q : ℕ) (p : Base) := numbers plane family (J b D) q p

theorem H_actual (q : ℕ) (p : Base) :
    actual plane family (J b D) q p = H b D q p :=
  congrFun (actual_eq plane family (J b D) q totalAtlas) p

theorem ordinary_zero (hp : p ≠ b) : H b D 0 p = 1 :=
  (ordinary b D hp 0).trans hzero_dimension

theorem ordinary_first (hp : p ≠ b) : H b D 1 p = 0 := by
  let _ := complexModule sphere_atlas.scalars O.unit 1
  have := ProjectiveLine.finite sphere_atlas.coherent 1
  exact (ordinary b D hp 1).trans (Module.finrank_zero_iff.mpr h1_structure)

theorem H_zero (hd : D.Finite) (he : D.Nonempty) (p : Base) :
    H b D 0 p = if p = b then D.ncard else 1 := by
  split
  · subst p
    exact special_zero b D hd he
  · exact ordinary_zero b D ‹_›

theorem H_one (hd : D.Finite) (he : D.Nonempty) (p : Base) :
    H b D 1 p = if p = b then D.ncard - 1 else 0 := by
  split
  · subst p
    exact (special_higher b D hd 0).trans (dimension_finite hd he)
  · exact ordinary_first b D ‹_›

theorem H_higher (hd : D.Finite) (q : ℕ) (p : Base) :
    H b D (q+2) p = 0 := by
  by_cases e : p = b
  · subst p
    let _ := complexModule sphere_atlas.scalars (O.vanishingIdeal D) (q+2)
    have hc := sphere_atlas.ideal_coherent (sphere_atlas.analytic_finite hd)
    have := ProjectiveLine.finite hc (q+2)
    exact (special_higher b D hd (q+1)).trans (Module.finrank_zero_iff.mpr (ProjectiveLine.vanishing hc q))
  let _ := complexModule sphere_atlas.scalars O.unit (q+2)
  have := ProjectiveLine.finite sphere_atlas.coherent (q+2)
  exact (ordinary b D e (q+2)).trans (Module.finrank_zero_iff.mpr
    (ProjectiveLine.vanishing sphere_atlas.coherent q))

abbrev directImage (q : ℕ) := Parameter.image family (J b D) q

theorem zero_higher (hd : D.Finite) (q : ℕ) : IsZero (directImage b D (q+2)) :=
  Curve.vanishing plane family (J b D) _ totalAtlas (regular_J b D)
    (supported_J b D) (coherent_J b D hd) (H_higher b D hd q)

end Oka.Grauert.ProjectiveFamily
