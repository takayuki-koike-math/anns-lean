module

public import ANNS.ChapterI.CylinderPushDerivative

/-! # I.8.46. The corrected vertical primitive respects parallel frames. -/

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

open scoped Distributions
open ExteriorDerivative
local notation "D₀" => (product c hc A)
local notation "U₀" => (Set.prod (Ioo (0:ℝ) 1) (univ : Set M))
local notation "S₀" => (supported c hc A univ)
local notation "S₁" => (supported C₀ c₀ D₀ U₀)
local notation "d₀" => (compactD c hc A univ)
local notation "d₁" => (compactD C₀ c₀ D₀ U₀)

variable (θ : TestFunction interval ℝ ⊤)
def correctedFunction (η : Forms D₀ (p+1)) (z : ℝ × M) :
    (ℝ × E) [⋀^Fin p]→L[ℝ] Fib :=
  horizontalLift (fiberIntegral c hc A η z.1 z.2-
    (∫ s in (0:ℝ)..z.1,θ s) • fiberIntegral c hc A η 1 z.2)

theorem corrected_chart (η : Forms D₀ (p+1)) (j : A.Index) (t : ℝ) {x : E}
    (hx : x ∈ (A.chart j).target) :
    coordinate D₀ (cylinderSection c hc (correctedFunction c hc A θ η)) j (t,x)=
      corrected θ (coordinate D₀ η.val j) (t,x) := by
  rw [total_coordinate c hc A _ j t hx]
  unfold correctedFunction
  rw [change_lift,map_sub,map_smul]
  have h (b : ℝ) := fiberIntegral_chart c hc A η b j hx
  simp_rw [horizontal_coordinate] at h
  rw [h,h]
  rfl

theorem corrected_germ (η : S₁ (p+1)) (j : A.Index) {x : E}
    (hx : x ∈ (A.chart j).target) {ξ : Tests (ℝ × E) Fib (p+1) (cylinder ⊤)}
    (he : ∀ᶠ y in 𝓝 x,∀ t : ℝ,coordinate D₀ η.val.val j (t,y)=ξ (t,y)) :
    ∀ᶠ y in 𝓝 x,∀ t : ℝ,
      coordinate D₀ (cylinderSection c hc (correctedFunction c hc A θ η.val)) j (t,y)=
        corrected θ (ξ : ℝ × E → _) (t,y) := by
  filter_upwards [(A.chart j).open_target.mem_nhds hx,he] with y hy h
  intro t
  rw [corrected_chart c hc A θ η.val j t hy]
  have ha (b : ℝ) : cylinderIntegral (coordinate D₀ η.val.val j) 0 b y=
      cylinderIntegral (ξ : ℝ × E → _) 0 b y := by
    apply intervalIntegral.integral_congr
    intro s _
    exact congrArg timeContraction (h s)
  change horizontalLift (cylinderIntegral (coordinate D₀ η.val.val j) 0 t y-
    (∫ s in (0:ℝ)..t,θ s) • cylinderIntegral (coordinate D₀ η.val.val j) 0 1 y)=_
  rw [ha,ha]
  rfl

def correctedForm (η : S₁ (p+1)) : Forms D₀ p := by
  refine ⟨cylinderSection c hc (correctedFunction c hc A θ η.val),?_⟩
  rintro j ⟨t,x⟩ hz
  have hx := (chart_target c hc A j (t,x)).mp hz
  obtain ⟨ξ,he⟩ := test_germ c hc A η j hx
  exact ((corrected_smooth θ.contDiff ξ.contDiff).contDiffAt.congr_of_eventuallyEq
    (strip_germ (corrected_germ c hc A θ η j hx he) t)).contDiffWithinAt

end ANNS.FlatCylinder
