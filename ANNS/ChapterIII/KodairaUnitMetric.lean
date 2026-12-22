module

public import ANNS.ChapterIII.KodairaCentral
public import ANNS.ChapterIII.UnitaryFlatCurvature
public import ANNS.ChapterIII.UnitaryDualPresentation

/-! # ANNS III.2.136. Vanishing of the Chern matrix for the unit metric -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge Plurisubharmonic Plurisubharmonic.PotentialCurrent Plurisubharmonic.Strict
open scoped ContDiff
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (b : A.Pure n)

theorem central_zero (u : L.data.IsUnitaryFlat) (x : X) :
    centralCurvature u.metric b x = 0 := by
  have he := u.theta_zero (Metric.center L.data b x)
  have hz : u.metric.lineTheta (Metric.center L.data b x).val = 0 := by
    change (u.metric.Θ ⊤).val (Metric.center L.data b x) 0 0 = _
    rw [he,Matrix.zero_apply]
  rw [centralCurvature,curvatureMatrix,hz,smul_zero,map_zero]
  ext i j
  simp only [Fundamental.read,Matrix.of_apply,map_zero,Finsupp.zero_apply,zero_mul,Matrix.zero_apply]

def unitMetric (A : Atlas X) : (HolBundle.Line.trivial A).data.Metric :=
  (IsUnitaryFlat.trivial A 1).metric

theorem unit_curvature (x : X) : centralCurvature (unitMetric A) b x = 0 :=
  central_zero (HolBundle.Line.trivial A) b (IsUnitaryFlat.trivial A 1) x
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
