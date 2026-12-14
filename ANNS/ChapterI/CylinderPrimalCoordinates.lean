module

public import ANNS.ChapterI.CylinderPrimalAtlas
public import ANNS.ChapterI.ManifoldHomotopyCoordinates

/-! # I.8.46. Product chart changes for tangent forms with flat coefficients. -/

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


open ContinuousAlternatingMap ChartTangentMaps

def frame (j : A.Index) (y : E) : Fib →L[ℂ] Fib :=
  (trivializationAt Fib (c.NativeFiber (F:=Fib) hc) (A.point j)).continuousLinearMapAt ℂ ((A.chart j).symm y)

def horizontalChange (j : A.Index) (y : E) (p : ℕ) :
    (E [⋀^Fin p]→L[ℝ] Fib) →L[ℝ] (E [⋀^Fin p]→L[ℝ] Fib) :=
  ((ConnectionForms.coefficientAction E Fib p (frame c hc A j y)).restrictScalars ℝ).comp
    (compContinuousLinearMapCLM (show E →L[ℝ] E from inverseTangent (A.chart j) y))

def totalChange (j : A.Index) (y : E) (p : ℕ) :
    ((ℝ × E) [⋀^Fin p]→L[ℝ] Fib) →L[ℝ] ((ℝ × E) [⋀^Fin p]→L[ℝ] Fib) :=
  ((ConnectionForms.coefficientAction (ℝ × E) Fib p (frame c hc A j y)).restrictScalars ℝ).comp
    (compContinuousLinearMapCLM ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (show E →L[ℝ] E from inverseTangent (A.chart j) y)))

theorem horizontal_coordinate (α : M → E [⋀^Fin p]→L[ℝ] Fib) (j : A.Index) (y : E) :
    coordinate A (baseSection c hc α) j y=horizontalChange c hc A j y p (α ((A.chart j).symm y)) := rfl

theorem total_coordinate (η : ℝ × M → (ℝ × E) [⋀^Fin p]→L[ℝ] Fib)
    (j : A.Index) (t : ℝ) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate (product c hc A) (cylinderSection c hc η) j (t,y)=
      totalChange c hc A j y p (η (t,(A.chart j).symm y)) := by
  have h := ManifoldHomotopy.sourceLift_mfderiv (A.chart j)
    (A.modelCover.chart_smooth j) t hy
  rw [← modelWithCornersSelf_prod] at h
  have hh : inverseTangent ((product c hc A).chart j) (t,y) =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (inverseTangent (A.chart j) y) := h
  have he (v : Fib) : frame c hc A j y v =
      c.transition (c.cover (A.point j)).choose (c.cover ((A.chart j).symm y)).choose
        ((A.chart j).symm y) • v := by
    have hm := (c.flatVectorCore (F:=Fib) hc).localTriv_continuousLinearMapAt
      (A.coefficientCover.source_subset j ((A.chart j).map_target hy))
    exact congrArg (fun L ↦ L v) hm
  apply ContinuousAlternatingMap.ext
  intro v
  rw [FlatMaps.Along.coord_eval c₀ (product c hc A) _ j ((chart_target c hc A j (t,y)).mpr hy)]
  erw [hh]
  exact (he _).symm

end ANNS.FlatCylinder
