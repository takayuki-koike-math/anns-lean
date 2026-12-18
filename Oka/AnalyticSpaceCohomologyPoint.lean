module

public import Oka.AnalyticSpaceBasePointEquiv
public import Oka.PointCohomology
public import Oka.AnalyticSpaceValues
public import Oka.AnalyticSpaceBasePointFinite
public import Oka.AnalyticSpaceBaseStructureFlat

/-! Absolute cohomology is mathlib sheaf cohomology on the underlying abelian sheaf, with its complex scalar action. Direct image to the point computes it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)

def H (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) (q : ℕ) : ModuleCat.{0} ℂ :=
  let _ := Serre.complexModule X.scalars M q
  ModuleCat.of ℂ ((under M).H q)

def point (g : W ⟶ pt) (N : SheafOfModules.{0} W.R) (q : ℕ) (p : pt) :
    G pt.scalars ((image g q).obj N) p ≃ₗ[ℂ] ↥(H W N q) := by
  let _ := Serre.sectionsModule pt.scalars ((image g q).obj N)
  let t : PointSupported p ((image g q).obj N) := fun x _ => Subsingleton.elim x p
  have r : (Transfer.pull g.lift.σ ⊤).comp pt.scalars = W.scalars := RingHom.ext g.constants
  let e : Sec ((image g q).obj N) ⊤ ≃ₗ[ℂ] ↥(H W N q) := by
    unfold H
    rw [← r]
    exact Serre.pointEquiv g.lift.σ pt.scalars N q
  exact (sectionsEquiv pt.scalars t).symm.trans e

theorem finite (g : W ⟶ pt) (N : SheafOfModules.{0} W.R) (q : ℕ)
    (h : ProperSupport g.base N) (m : Coherent W.R N) :
    FiniteDimensional ℂ ↥(H W N q) := by
  let _ := BaseChange.point_finite _ (on_support g h m q).1 star
  let e := point g N q star
  exact Module.Finite.of_surjective e.toLinearMap e.surjective
end Cohomology
end Oka.Grauert.AnalyticSpace
