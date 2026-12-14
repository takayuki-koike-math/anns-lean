module

public import ANNS.ChapterI.AdditiveCoveringTangents
public import ANNS.ChapterI.CircleBundleCharts
public import ANNS.ChapterI.RealCotangentInclusion
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! # Actual tangent and cotangent coordinates of the circle

The unit tangent is the derivative of the covering projection. Evaluation
on this vector identifies each genuine cotangent fiber with the real line;
in every angle chart it is exactly the usual coordinate of a covector.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CircleStandard

variable (T : ℝ) [Fact (0 < T)]

def tangentCoordinate (x : AddCircle T) : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x ≃L[ℝ] ℝ :=
  ((covering T).tangentFrame x).symm.trans coordinate

def cotangentCoordinate (x : AddCircle T) :
    (TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) ≃L[ℝ] ℝ :=
  ((tangentCoordinate T x).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    ContinuousLinearMap.toSpanSingletonCLE.symm

theorem cotangentCoordinate_apply (x : AddCircle T)
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) :
    cotangentCoordinate T x ξ=ξ ((covering T).tangentFrame x (coordinate.symm 1)) := rfl

theorem cotangentCoordinate_eq_zero_iff (x : AddCircle T)
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) :
    cotangentCoordinate T x ξ=0 ↔ ξ=0 := (cotangentCoordinate T x).map_eq_zero_iff

theorem tangentFrame_smallChart (a x : AddCircle T) (hx : x ∈ (smallChart T a).source) :
    ((covering T).tangentFrame x).toContinuousLinearMap=
      ChartTangentMaps.inverseTangent (smallChart T a) (smallChart T a x) := by
  have hq : (covering T).projection (smallChart T a x)=x := by
    rw [← smallChart_symm T a]
    exact (smallChart T a).left_inv hx
  rw [(covering T).tangentFrame_eq_projection x hq]
  unfold ChartTangentMaps.inverseTangent
  rw [smallChart_symm]

theorem tangentFrame_chartAt (a x : AddCircle T) (hx : x ∈ (chartAt (Fin 1 → ℝ) a).source) :
    ((covering T).tangentFrame x).toContinuousLinearMap=
      ChartTangentMaps.inverseTangent (chartAt (Fin 1 → ℝ) a) (chartAt (Fin 1 → ℝ) a x) := by
  have hs : ⇑(chartAt (Fin 1 → ℝ) a).symm=⇑(covering T).projection :=
    (covering T).liftChart_symm _
  have hq : (covering T).projection (chartAt (Fin 1 → ℝ) a x)=x := by
    rw [← hs]
    exact (chartAt (Fin 1 → ℝ) a).left_inv hx
  rw [(covering T).tangentFrame_eq_projection x hq]
  unfold ChartTangentMaps.inverseTangent
  rw [hs]

theorem tangentFrame_symmL (a x : AddCircle T) (hx : x ∈ (chartAt (Fin 1 → ℝ) a).source) :
    (trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ,Fin 1 → ℝ)) a).symmL ℝ x=
      ((covering T).tangentFrame x).toContinuousLinearMap := by
  rw [TangentBundle.symmL_trivializationAt hx]
  rw [tangentFrame_chartAt T a x hx]
  simp only [extChartAt,OpenPartialHomeomorph.extend,mfld_simps]
  rfl

end ANNS.CircleStandard
