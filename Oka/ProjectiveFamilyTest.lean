module

public import Oka.ProjectiveFamilyStein
public import Oka.CurveParameterGood

/-! The trace specialization test holds everywhere for the structure sheaf. For the marked ideal it fails in degree zero exactly for two or more marked points at the distinguished fibre. -/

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

theorem structure_good (q : ℕ) (p : Base) :
    TraceChange.Good project.lift q p totalSpace.scalars structureModule := by
  apply (trace_iff plane family structureModule q totalAtlas totalAtlas.scalars p
    (properSupport_of_proper proper _) totalAtlas.coherent.1 regular).mpr
  apply (actual_comparison plane family structureModule q totalAtlas regular
    (properSupport_of_proper proper _) totalAtlas.coherent p).mpr
  refine ⟨0,zero_free (V := ⊤) ?_ trivial⟩
  intro W _ t
  exact congrArg (fun α => action α W t) ((IsZero.iff_id_eq_zero _).mp (structure_zero q))

include hd in
theorem ideal_good_iff (he : D.Nonempty) (p : Base) :
    TraceChange.Good project.lift 0 p totalSpace.scalars (J b D) ↔
      p ≠ b ∨ D.ncard ≤ 1 :=
  (trace_iff plane family (J b D) 0 totalAtlas totalAtlas.scalars p (supported_J b D)
    (coherent_J b D hd).1 (regular_J b D)).trans (base_change_zero b D hd he p)

include hd in
theorem higher_good (q : ℕ) (p : Base) :
    TraceChange.Good project.lift (q+1) p totalSpace.scalars (J b D) :=
  (trace_iff plane family (J b D) (q+1) totalAtlas totalAtlas.scalars p (supported_J b D)
    (coherent_J b D hd).1 (regular_J b D)).mpr (base_change_higher b D hd q p)
end Oka.Grauert.ProjectiveFamily
