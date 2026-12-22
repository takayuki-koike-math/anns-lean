module

public import ANNS.ChapterIII.KodairaProductCurvature
public import ANNS.ChapterIII.KodairaUnitMetric

/-! # ANNS III.2.136. Curvature of every tensor power with its inverse canonical twist -/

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

variable [T2Space X] [ParacompactSpace X]

def powerMetric : (j : ℕ) → (HolBundle.Line.power L j).data.Metric
  | 0 => unitMetric A
  | j+1 => productMetric (HolBundle.Line.power L j) L (powerMetric j) h

theorem power_curvature (j : ℕ) (x : X) :
    centralCurvature (powerMetric L h j) b x = j • centralCurvature h b x := by
  induction j with
  | zero => exact (unit_curvature b x).trans (zero_smul ℕ _).symm
  | succ j ih =>
    exact (productMetric_curvature (HolBundle.Line.power L j) (powerMetric L h j) b L h x).trans
      (by rw [ih,succ_nsmul])

abbrev inverseCanonical (b : A.Pure n) := HolBundle.Line.dual (Tangent.canonical b)

variable (k : (inverseCanonical b).data.Metric)

def twistedPower (j : ℕ) : (adjointTwist b (HolBundle.Line.power L j)).data.Metric :=
  productMetric (HolBundle.Line.power L j) (inverseCanonical b) (powerMetric L h j) k

theorem twisted_curvature (j : ℕ) (x : X) :
    centralCurvature (twistedPower L h b k j) b x =
      (j : ℂ) • centralCurvature h b x + centralCurvature k b x := by
  refine (productMetric_curvature (HolBundle.Line.power L j) (powerMetric L h j)
    b (inverseCanonical b) k x).trans ?_
  rw [power_curvature,Nat.cast_smul_eq_nsmul]
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
