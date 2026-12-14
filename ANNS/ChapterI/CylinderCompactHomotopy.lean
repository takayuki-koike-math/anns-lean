module

public import ANNS.ChapterI.CylinderInsertDerivative
public import ANNS.ChapterI.CylinderCorrectionSupport

/-! # I.8.46. The global corrected chain homotopy with compact support. -/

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

variable [T2Space M] (θ : TestFunction interval ℝ ⊤) (hθ : (∫ s in (0:ℝ)..1,θ s)=1)
theorem compact_homotopy (η : S₁ (p+1)) :
    d₁ p (correction c hc A θ hθ η)+correction c hc A θ hθ (d₁ (p+1) η)=
      η-insertLM c hc A θ p (push c hc A p η) := by
  apply Subtype.ext
  apply forms_ext D₀
  rintro j ⟨t,x⟩ hz
  have hx := (chart_target c hc A j (t,x)).mp hz
  obtain ⟨ξ,he⟩ := test_germ c hc A η j hx
  let T := coordinateFormLM (p:=p+1) D₀ j (t,x)
  change T ((d₁ p (correction c hc A θ hθ η)).val+(correction c hc A θ hθ (d₁ (p+1) η)).val)=
    T (η.val-(insertLM c hc A θ p (push c hc A p η)).val)
  rw [map_add,map_sub]
  have h₁ : coordinate D₀ (correction c hc A θ hθ η).val.val j =ᶠ[𝓝 (t,x)]
      corrected θ (ξ : ℝ × E → _) :=
    strip_germ (corrected_germ c hc A θ η j hx he) t
  have h₂ : T (correction c hc A θ hθ (d₁ (p+1) η)).val=
      corrected θ (extDeriv (ξ : ℝ × E → _)) (t,x) := by
    have hh := (corrected_germ c hc A θ _ j hx (derivative_germ c hc A η j hx he)).self_of_nhds t
    rw [show (testD (ℝ × E) Fib (p+1) (cylinder ⊤) ξ : ℝ × E → _)=
      extDeriv (ξ : ℝ × E → _) from funext (testD_apply _ _ _ _ ξ)] at hh
    exact hh
  have h₃ : T (insertLM c hc A θ p (push c hc A p η)).val=
      thomFunction θ (cylinderIntegral (ξ : ℝ × E → _) 0 1) (t,x) := by
    have hh := insert_chart c hc A θ (push c hc A p η).val j hz
    unfold thomFunction at hh
    simp only [ (push_germ c hc A η j hx he).eq_of_nhds] at hh
    exact hh
  rw [h₂,h₃,show T η.val=ξ (t,x) from he.self_of_nhds t]
  change coordinate D₀ (d₁ p (correction c hc A θ hθ η)).val.val j (t,x)+_=_
  rw [compactD_chart C₀ c₀ D₀ U₀ _ j hz,h₁.extDeriv_eq]
  exact corrected_homotopy ⊤ θ ξ (t,x)

end ANNS.FlatCylinder
