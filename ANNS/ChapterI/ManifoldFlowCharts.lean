module

public import ANNS.ChapterI.FlowRegularity
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth coordinate vector fields for ANNS I.8.2 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace ANNS.ManifoldFlowCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (v : (x : M) → TangentSpace 𝓘(ℝ,E) x) (p : M)

def coordinateField : E → E := fun y ↦
  tangentCoordChange 𝓘(ℝ,E) ((chartAt E p).symm y) p ((chartAt E p).symm y)
    (v ((chartAt E p).symm y))

theorem coordinateField_smooth
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M))) :
    ContDiffOn ℝ ∞ (coordinateField v p) (chartAt E p).target := by
  have hlocal := ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).contMDiffOn_section_baseSet_iff).mp
    hv.contMDiffOn
  have hcomp := hlocal.comp (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := p))
    (fun y hy ↦ (chartAt E p).map_target hy)
  change ContDiffOn ℝ ∞ (fun y ↦
    tangentCoordChange 𝓘(ℝ,E) ((chartAt E p).symm y) p ((chartAt E p).symm y)
      (v ((chartAt E p).symm y))) (chartAt E p).target
  simpa only [TangentBundle.trivializationAt_apply,
    tangentCoordChange_def,extChartAt,mfld_simps,comp_def] using hcomp.contDiffOn

/-- A coordinate solution transported back by its chart is an actual manifold integral curve. -/
theorem integralCurve_of_coordinate {γ : ℝ → E} {S : Set ℝ}
    (hm : MapsTo γ S (chartAt E p).target)
    (hγ : ∀ t ∈ S,HasDerivAt γ (coordinateField v p (γ t)) t) :
    IsMIntegralCurveOn ((chartAt E p).symm ∘ γ) v S := by
  intro t ht
  let x := (chartAt E p).symm (γ t)
  have hx : x ∈ (extChartAt 𝓘(ℝ,E) p).source := by
    simpa only [mfld_simps] using (chartAt E p).map_target (hm ht)
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ,E)) x
  have hder : HasDerivAt γ (tangentCoordChange 𝓘(ℝ,E) x p x (v x)) t := hγ t ht
  have hcurve : HasDerivAt ((extChartAt 𝓘(ℝ,E) x) ∘ (extChartAt 𝓘(ℝ,E) p).symm ∘ γ)
      (v x) t := by
    rw [← tangentCoordChange_self (I := 𝓘(ℝ,E)) (x := x) (z := x) (v := v x) hxx,
      ← tangentCoordChange_comp (I := 𝓘(ℝ,E)) (x := p) ⟨⟨hxx,hx⟩,hxx⟩]
    rw [← comp_assoc]
    apply HasFDerivAt.comp_hasDerivAt _ _ hder
    have hc := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ,E)) ⟨hx,hxx⟩
    have hright : (extChartAt 𝓘(ℝ,E) p) x = γ t := (chartAt E p).right_inv (hm ht)
    rw [hright] at hc
    simpa only [mfld_simps,hasFDerivWithinAt_univ] using hc
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨?_,?_⟩
  · exact ((chartAt E p).continuousAt_symm (hm ht)).comp (hγ t ht).continuousAt
  · apply HasDerivWithinAt.hasFDerivWithinAt
    simpa only [mfld_simps,hasDerivWithinAt_univ,comp_def,extChartAt] using hcurve

end ANNS.ManifoldFlowCharts
