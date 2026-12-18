module

public import Oka.ProjectiveFamilyAway
public import Oka.CohomologyLinearMaps
public import Oka.FiniteComparisonLinear
public import Oka.SphereDirect

/-! Reduction to the vector space dimensions on the sphere, with the actual scalar actions. -/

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

abbrev totalDim (L : SheafOfModules.{0} A.R) (q : ℕ) :=
  let _ := complexModule totalAtlas.scalars L q
  Module.finrank ℂ ((under L).H q)

abbrev sphereDim (L : SheafOfModules.{0} O.R) (q : ℕ) :=
  let _ := complexModule sphere_atlas.scalars L q
  Module.finrank ℂ ((under L).H q)

theorem totalIso {L M : SheafOfModules.{0} A.R} (i : L ≅ M) (q : ℕ) :
    totalDim L q = totalDim M q :=
  let _ := complexModule totalAtlas.scalars L q
  let _ := complexModule totalAtlas.scalars M q
  (linearIso totalAtlas.scalars q i).finrank_eq

theorem along_dim (p : Base) (L : SheafOfModules.{0} O.R) (q : ℕ) :
    totalDim (along p L) q = sphereDim L q := by
  let _ := complexModule ((pull (sliceMap p).ringMap ⊤).comp totalAtlas.scalars) L q
  let _ := complexModule totalAtlas.scalars (along p L) q
  have he := (FiniteComparison.linear (sliceMap p).ringMap L
    (ClosedSupport.finite (embedding p)) totalAtlas.scalars q).finrank_eq
  rw [(sliceMap p).scalars sphere_atlas totalAtlas] at he
  exact he.symm

theorem number_dim (p : Base) (q : ℕ) :
    numbers plane family (J b D) q p = totalDim (reduction b D p) q := by
  unfold numbers Parameter.hdim
  have he : (pull family.σ ⊤).comp plane.atlas.scalars = totalAtlas.scalars :=
    projection.scalars totalAtlas plane.atlas
  rw [he]

theorem ordinary (hp : p ≠ b) (q : ℕ) :
    numbers plane family (J b D) q p = sphereDim O.unit q :=
  (number_dim b D p q).trans
    ((totalIso (offIso b D hp) q).trans (along_dim p O.unit q))

end Oka.Grauert.ProjectiveFamily
