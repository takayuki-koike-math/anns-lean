module

public import ANNS.ChapterI.CylinderPrimalCoordinates

/-! # I.8.46. Algebra of the time splitting under changes of parallel frame. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatCylinder

open Bundle CousinData BundleConnection.Primal FormHomotopy CompactCylinder
set_option synthInstance.maxHeartbeats 550000
set_option synthInstance.maxSize 65536
variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℝ × E)
local notation "Fib" => (Fin r → ℂ)
attribute [local instance] FlatMaps.charts FlatMaps.smooth
local notation "π₀" => (FlatMaps.projection ℝ M)
local notation "C₀" => (Cocycle.pullback c π₀)
local notation "c₀" => (Cocycle.pullback_isFlat c π₀ hc)


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem change_contraction (j : A.Index) (y : E) (w : (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] Fib) :
    timeContraction (totalChange c hc A j y (p+1) w)=
      horizontalChange c hc A j y p (timeContraction w) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let l : E →L[ℝ] E := ChartTangentMaps.inverseTangent (A.chart j) y
  change frame c hc A j y (w (((ContinuousLinearMap.id ℝ ℝ).prodMap l) ∘
      Matrix.vecCons (1,0) (fun i ↦ (0,v i))))=
    frame c hc A j y (w (Matrix.vecCons (1,0) (fun i ↦ (0,l (v i)))))
  apply congrArg (frame c hc A j y)
  apply congrArg w
  funext i
  cases i using Fin.cases <;> simp

theorem change_horizontal (j : A.Index) (y : E) (w : (ℝ × E) [⋀^Fin p]→L[ℝ] Fib) :
    horizontal (totalChange c hc A j y p w)=
      horizontalChange c hc A j y p (horizontal w) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem change_lift (j : A.Index) (y : E) (w : E [⋀^Fin p]→L[ℝ] Fib) :
    totalChange c hc A j y p (horizontalLift w)=horizontalLift (horizontalChange c hc A j y p w) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem change_wedge (j : A.Index) (y : E) (w : E [⋀^Fin p]→L[ℝ] Fib) :
    totalChange c hc A j y (p+1) (timeWedge w)=timeWedge (horizontalChange c hc A j y p w) := by
  apply cylinder_form_ext
  · rw [change_horizontal,horizontal_timeWedge,horizontal_timeWedge,map_zero]
  rw [change_contraction,timeContraction_timeWedge,timeContraction_timeWedge]

end ANNS.FlatCylinder
