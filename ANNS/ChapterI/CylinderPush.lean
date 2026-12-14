module

public import ANNS.ChapterI.PrimalCompactComplex

/-! # I.8.46. Integration has compact projected support and is complex linear. -/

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

theorem zero_off_projection (η : Forms D₀ (p+1)) (b : ℝ) {K : Set (ℝ × M)}
    (hs : ∀ z,z ∉ K → η.val z=0) {x : M} (hx : x ∉ Prod.snd '' K) :
    fiberIntegral c hc A η b x=0 := by
  have he (s : ℝ) : rawCylinder c hc η.val (s,x)=0 :=
    hs (s,x) (fun h ↦ hx ⟨(s,x),h,rfl⟩)
  simp [fiberIntegral,he]

def pushForm (η : S₁ (p+1)) : S₀ p := by
  refine ⟨⟨baseSection c hc (fiberIntegral c hc A η.val 1),?_⟩,?_⟩
  · intro j
    apply (cylinderIntegral_smooth (A.chart j).open_target (η.val.property j)
      (a:=0) (b:=1) (fun z hz ↦ (chart_target c hc A j z).mpr hz.2)).congr
    exact fun _ hy ↦ fiberIntegral_chart c hc A η.val 1 j hy
  · obtain ⟨K,hK,_,hs⟩ := η.property
    exact ⟨Prod.snd '' K,hK.image continuous_snd,subset_univ _,
      fun _ hx ↦ zero_off_projection c hc A η.val 1 hs hx⟩

def push (p : ℕ) : S₁ (p+1) →ₗ[ℂ] S₀ p where
  toFun := pushForm c hc A
  map_add' η ζ := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    let f := rawCylinder c hc η.val.val
    let g := rawCylinder c hc ζ.val.val
    change (∫ t in (0:ℝ)..1,timeContraction (f (t,x)+g (t,x)))=
      (∫ t in (0:ℝ)..1,timeContraction (f (t,x)))+(∫ t in (0:ℝ)..1,timeContraction (g (t,x)))
    simp_rw [map_add]
    exact intervalIntegral.integral_add ((time_continuous c hc A η.val x).intervalIntegrable 0 1)
      ((time_continuous c hc A ζ.val x).intervalIntegrable 0 1)
  map_smul' a η := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    let f := rawCylinder c hc η.val.val
    change (∫ t in (0:ℝ)..1,timeContraction (a • f (t,x)))=
      a • (∫ t in (0:ℝ)..1,timeContraction (f (t,x)))
    simp_rw [timeContraction_complex_smul]
    exact intervalIntegral.integral_smul a _

theorem push_chart (η : S₁ (p+1)) (j : A.Index) {x : E} (hx : x ∈ (A.chart j).target) :
    coordinate A (push c hc A p η).val.val j x=
      cylinderIntegral (coordinate D₀ η.val.val j) 0 1 x :=
  fiberIntegral_chart c hc A η.val 1 j hx

end ANNS.FlatCylinder
