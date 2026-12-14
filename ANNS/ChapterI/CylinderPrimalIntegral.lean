module

public import ANNS.ChapterI.CylinderPrimalChanges

/-! # I.8.46. Bochner integration along time in the actual pullback bundle. -/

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

local notation "D₀" => (product c hc A)

theorem change_injective (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source) :
    Injective (horizontalChange c hc A j (A.chart j x) p) := by
  intro α β he
  exact coordinate_injective_at A (baseSection c hc (fun _ ↦ α)) (baseSection c hc (fun _ ↦ β))
    j hx he

theorem time_continuous (η : Forms D₀ (p+1)) (x : M) :
    Continuous (fun t : ℝ ↦ timeContraction (rawCylinder c hc η.val (t,x))) := by
  obtain ⟨j,hx⟩ := A.modelCover.covers x
  let T := horizontalChange c hc A j (A.chart j x) p
  let : FiniteDimensional ℂ (E [⋀^Fin p]→L[ℝ] Fib) := ExteriorPairing.finiteDimensional_form
  let : FiniteDimensional ℝ (E [⋀^Fin p]→L[ℝ] Fib) := Module.Finite.trans ℂ _
  have hi : Injective T.toLinearMap := change_injective c hc A j hx
  let e := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  apply e.toHomeomorph.isInducing.continuous_iff.mpr
  have h := (η.property j).continuousOn.comp_continuous
    (continuous_id.prodMk (continuous_const (y:=A.chart j x)))
    (fun t ↦ (chart_target c hc A j (t,A.chart j x)).mpr ((A.chart j).map_source hx))
  apply ((timeContraction (E:=E) (F:=Fib) (p:=p)).continuous.comp h).congr
  intro t
  have h₀ := total_coordinate c hc A (rawCylinder c hc η.val) j t ((A.chart j).map_source hx)
  rw [(A.chart j).left_inv hx] at h₀
  symm
  exact (change_contraction c hc A j _ _).symm.trans (congrArg timeContraction h₀.symm)

def fiberIntegral (η : Forms D₀ (p+1)) (b : ℝ) (x : M) : E [⋀^Fin p]→L[ℝ] Fib :=
  ∫ t in (0:ℝ)..b,timeContraction (rawCylinder c hc η.val (t,x))

theorem fiberIntegral_chart (η : Forms D₀ (p+1)) (b : ℝ) (j : A.Index)
    {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A (baseSection c hc (fiberIntegral c hc A η b)) j y=
      cylinderIntegral (coordinate D₀ η.val j) 0 b y := by
  rw [horizontal_coordinate]
  unfold fiberIntegral
  rw [← (horizontalChange c hc A j y p).intervalIntegral_comp_comm
    ((time_continuous c hc A η _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  have h₀ := total_coordinate c hc A (rawCylinder c hc η.val) j t hy
  exact (change_contraction c hc A j _ _).symm.trans (congrArg timeContraction h₀.symm)

end ANNS.FlatCylinder
