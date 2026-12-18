module

public import Oka.SphereFunctions
public import Oka.SphereCohomology
public import Oka.PointObstructions

/-! Nonzero first higher direct image for a proper map with a complex curve as fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre Remmert


abbrev zeroPoint := phi false 0
abbrev infinityPoint := phi true 0
abbrev ends : Set Sphere := {zeroPoint,infinityPoint}
abbrev ideal := O.vanishingIdeal ends

theorem distinct : zeroPoint ≠ infinityPoint := by
  intro e
  have h := congrArg (fun x : Sphere => x.val) e
  exact OnePoint.coe_ne_infty 0 (h.trans param_true_zero)

theorem ends_finite : ends.Finite := (finite_singleton _).insert _

theorem ideal_coherent : Coherent O.R ideal :=
  sphere_atlas.ideal_coherent (sphere_atlas.analytic_finite ends_finite)

theorem nontrivial_h1 : Nontrivial ((under ideal).H 1) := by
  let _ : Nonempty (↥({infinityPoint} : Set Sphere)) := ⟨⟨_,rfl⟩⟩
  have h : Isolated ends := finite_isolated ends_finite
  have hi := obstructions_injective sphere_atlas (D := {infinityPoint}) (p := zeroPoint)
    h distinct global_constant
  exact hi.nontrivial

theorem nontrivial_R1 : Nontrivial (Sec (higher ideal 1) ⊤) :=
  direct_nontrivial nontrivial_h1

theorem finite_h1 :
    let _ := complexModule sphere_atlas.scalars ideal 1
    FiniteDimensional ℂ ((under ideal).H 1) := finite ideal_coherent 1

theorem coherent_R1 : Coherent point.R (higher ideal 1) := direct_coherent ideal_coherent 1

end Oka.Grauert.ProjectiveLine
