module

public import ANNS.ChapterIII.KodairaProductMetric
public import ANNS.ChapterIII.CurvatureMetricCharts

/-! # ANNS III.2.136. Frame independence at a point and the Hessian of a smooth change -/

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

theorem central_in (e : L.data.Frame T) (hx : x ∈ T) :
    centralCurvature h b x =
      Strict.matrix (h.weight (L.data.display ⟨n,b.coord x⟩ (b.admitted x) e) ∘
        (b.coord x).symm) (b.coord x x) := by
  let d := L.data.display ⟨n,b.coord x⟩ (b.admitted x) e
  have hz := d.to_domain (show x ∈ d.base from ⟨b.mem x,hx⟩)
  have ha := (Metric.center L.data b x).val.to_domain (Metric.center_mem L.data b x)
  exact ((matrixIn_curvature h b (b.admitted x) (L.data.localFrame (L.data.cover x).choose)
    ha).symm.trans (matrixIn_curvature h b (b.admitted x) e hz)).trans (curvature_levi h d ⟨_,hz⟩)

def hessianAt (b : A.Pure n) (v : X → ℝ) (y : X) : OneOne.Mat n :=
  Strict.matrix (v ∘ (b.coord y).symm) (b.coord y y)

theorem central_shift {v : X → ℝ} (hv : A.RealCOn ∞ v univ) (x : X) :
    centralCurvature (LineWeights.shift h hv) b x =
      centralCurvature h b x + hessianAt b v x := by
  let e := L.data.localFrame (L.data.cover x).choose
  let d := L.data.display ⟨n,b.coord x⟩ (b.admitted x) e
  have ht := (L.data.cover x).choose_spec
  have hx : x ∈ d.base := ⟨b.mem x,ht⟩
  have hu := d.domain.isOpen.mem_nhds (d.to_domain hx)
  have he : ((LineWeights.shift h hv).weight d ∘ d.e.symm) =ᶠ[𝓝 (d.e x)]
      (h.weight d ∘ d.e.symm) + (v ∘ d.e.symm) := by
    filter_upwards [hu] with z hz
    exact LineWeights.shift_weight h hv d (d.from_domain hz)
  rw [central_in L _ b e ht,central_in L h b e ht]
  exact (same_hessian he).trans (matrix_add (((h.smooth_weight d).contDiffAt hu).of_le (by simp))
    (((LineWeights.chart_smooth hv d).contDiffAt hu).of_le (by simp)))
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
