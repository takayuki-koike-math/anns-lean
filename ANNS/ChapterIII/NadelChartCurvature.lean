module

public import ANNS.ChapterIII.NadelLineLimit

/-! # ANNS III.2.134. The lower curvature bound can be checked in one global chart and frame -/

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

include hs in
theorem global_display (y : X) : y ∈ (P.display ⟨n,d⟩ hd e).base := ⟨hs y,trivial⟩

include hd hs in
theorem lower_in_chart (h : P.Metric) (ε : X → ℝ)
    (hl : ∀ z ∈ d.target, (b.matrixIn (centralCurvature h b) d z -
      (ε (d.symm z) : ℂ) • baseEntries g d z).PosSemidef) :
    SmoothCurvatureLower g h ε := by
  intro y
  have hm := hl (d y) (d.map_source (hs y))
  rw [baseEntries_eq] at hm
  apply (Sylvester.posSemidef_pull _ (b.toPoint_ne hd (d.map_source (hs y)))).mp
  simpa only [matrixIn,pull,d.left_inv (hs y),Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using hm

def fullLine (f : H n → ℝ) (hf : ContDiffOn ℝ ∞ f d.target) : P.Metric :=
  chartLine (P.display ⟨n,d⟩ hd e) (global_display hd hs e) f (hf.mono fun _ hz ↦ hz.1)

theorem lower_of_hessian (f : H n → ℝ) (hf : ContDiffOn ℝ ∞ f d.target)
    (ε : X → ℝ)
    (hl : ∀ z ∈ d.target, (Levi.hessian (Hypersurface.lift f) z -
      (ε (d.symm z) : ℂ) • baseEntries g d z).PosSemidef) :
    SmoothCurvatureLower g (fullLine hd hs e f hf) ε := by
  apply lower_in_chart g hd hs
  intro z hz
  have hw : z ∈ (P.display ⟨n,d⟩ hd e).domain := ⟨hz,d.map_target hz,trivial⟩
  have he : b.matrixIn (centralCurvature (fullLine hd hs e f hf) b) d z =
      Levi.hessian (Hypersurface.lift f) z :=
    (matrixIn_curvature _ b hd e hw).trans (chart_curvature _ (global_display hd hs e)
      (hf.mono fun _ h ↦ h.1) hw)
  rw [he]
  exact hl z hz

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
