module

public import ANNS.ChapterI.CylinderTestGerm
public import ANNS.ChapterI.CylinderPush

/-! # I.8.46. Anticommutation with the differential, including the bottom degree. -/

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

theorem push_germ (η : S₁ (p+1)) (j : A.Index) {x : E} (hx : x ∈ (A.chart j).target)
    {ξ : Tests (ℝ × E) Fib (p+1) (cylinder ⊤)}
    (he : ∀ᶠ y in 𝓝 x,∀ t : ℝ,coordinate D₀ η.val.val j (t,y)=ξ (t,y)) :
    coordinate A (push c hc A p η).val.val j =ᶠ[𝓝 x] (integrate ⊤ ξ : E → _) := by
  filter_upwards [(A.chart j).open_target.mem_nhds hx,he] with y hy h
  rw [push_chart c hc A η j hy,integrate_apply]
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg timeContraction (h t)

variable [T2Space M]

theorem push_d_zero (η : S₁ 0) : push c hc A 0 (d₁ 0 η)=0 := by
  apply Subtype.ext
  apply forms_ext A
  intro j x hx
  obtain ⟨ξ,he⟩ := test_germ c hc A η j hx
  have h := (push_germ c hc A _ j hx (derivative_germ c hc A η j hx he)).eq_of_nhds
  rw [integrate_d_zero] at h
  exact h.trans (zero_chart c hc A j x).symm

theorem push_d (η : S₁ (p+1)) :
    push c hc A (p+1) (d₁ (p+1) η)+d₀ p (push c hc A p η)=0 := by
  apply Subtype.ext
  apply forms_ext A
  intro j x hx
  let T := coordinateFormLM (p:=p+1) A j x
  change T ((push c hc A (p+1) (d₁ (p+1) η)).val+(d₀ p (push c hc A p η)).val)=T 0
  rw [map_add,map_zero]
  obtain ⟨ξ,he⟩ := test_germ c hc A η j hx
  have h := (push_germ c hc A _ j hx (derivative_germ c hc A η j hx he)).eq_of_nhds
  change coordinate A (push c hc A (p+1) (d₁ (p+1) η)).val.val j x+
    coordinate A (d₀ p (push c hc A p η)).val.val j x=0
  rw [h,compactD_chart c hc A univ _ j hx,(push_germ c hc A η j hx he).extDeriv_eq]
  have hh := congrArg (fun w : Tests E Fib (p+1) ⊤ ↦ w x) (integrate_d_add_d_integrate ⊤ ξ)
  exact hh

end ANNS.FlatCylinder
