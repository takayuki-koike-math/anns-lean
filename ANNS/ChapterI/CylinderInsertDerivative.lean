module

public import ANNS.ChapterI.CylinderInsert

/-! # I.8.46. The Thom insertion anticommutes with the flat differential. -/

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

variable [T2Space M] (θ : TestFunction interval ℝ ⊤)

theorem d_insert (α : S₀ p) :
    d₁ (p+1) (insertLM c hc A θ p α)= -insertLM c hc A θ (p+1) (d₀ p α) := by
  apply Subtype.ext
  apply forms_ext D₀
  rintro j ⟨t,x⟩ hz
  have hx := (chart_target c hc A j (t,x)).mp hz
  let T := coordinateFormLM (p:=p+2) D₀ j (t,x)
  change coordinate D₀ (d₁ (p+1) (insertLM c hc A θ p α)).val.val j (t,x)=
    T (-(insertLM c hc A θ (p+1) (d₀ p α)).val)
  rw [map_neg,compactD_chart C₀ c₀ D₀ U₀ _ j hz]
  have hg : coordinate D₀ (insertLM c hc A θ p α).val.val j =ᶠ[𝓝 (t,x)]
      thomFunction θ (coordinate A α.val.val j) := by
    filter_upwards [((D₀).chart j).open_target.mem_nhds hz] with z hz'
    exact insert_chart c hc A θ α.val j hz'
  rw [hg.extDeriv_eq,show T (insertLM c hc A θ (p+1) (d₀ p α)).val=
    thomFunction θ (coordinate A (d₀ p α).val.val j) (t,x) from insert_chart c hc A θ _ j hz]
  have hβ : DifferentiableAt ℝ (fun z : ℝ × E ↦ θ z.1 • coordinate A α.val.val j z.2) (t,x) :=
    ((θ.contDiff.comp contDiff_fst).contDiffAt.smul
      (((α.val.property j).contDiffAt ((A.chart j).open_target.mem_nhds hx)).comp
        (t,x) contDiffAt_snd)).differentiableAt (by simp)
  unfold thomFunction
  rw [d_timeWedge hβ]
  change -timeWedge (extDeriv (θ t • coordinate A α.val.val j) x)=
    -timeWedge (θ t • coordinate A (d₀ p α).val.val j x)
  rw [extDeriv_smul,compactD_chart c hc A univ _ j hx]

end ANNS.FlatCylinder
