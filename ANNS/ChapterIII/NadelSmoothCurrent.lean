module

public import ANNS.ChapterIII.NadelChartCurvature
public import ANNS.ChapterIII.SmoothCurrentComparison

/-! # ANNS III.2.134. The current lower bound follows from the smooth pointwise inequality -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure n} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)
    (hs : ∀ y,y ∈ d.source) (e : P.Frame ⊤)

open Fundamental
variable {ε : X → ℝ} (h : P.Metric)

theorem lower_as_current (hc : Continuous ε) (hp : ∀ y,0 ≤ ε y)
    (hl : SmoothCurvatureLower g h ε) :
    SingularLower g (SingularMetric.ofSmooth h) ε := by
  apply (smooth_lower_iff g h hc hp).mpr
  intro a z
  have he : a.dim = n := dim_target a.admitted z.property.1 b
  subst n
  have hw : b.matrixIn (centralCurvature h b) a.e z = curvatureMatrix h a z := by
    let y := a.e.symm z
    have hy : y ∈ a.base := a.from_domain z.property
    have ha : a.e y = z := a.e.right_inv z.property.1
    have hf := pp_overlap h a (HolBundle.Presentation.Metric.center P b y).val hy
      (HolBundle.Presentation.Metric.center_mem P b y)
    rw [ha] at hf
    apply ppForm_single_injective
    rw [Pure.matrixIn,← back_oneOne]
    exact hf.symm
  rw [← hw,lowerMatrix]
  change (b.matrixIn _ _ _ - _ • baseEntries g a.e _).PosSemidef
  rw [baseEntries_eq]
  have hm := (Sylvester.posSemidef_pull _ (b.toPoint_ne a.admitted z.property.1)).mpr
    (hl (a.e.symm z))
  simpa only [matrixIn,pull,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using hm

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
