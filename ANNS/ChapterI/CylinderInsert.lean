module

public import ANNS.ChapterI.CylinderPushDerivative

/-! # I.8.46. The compact Thom insertion in a pullback bundle. -/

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

def insertFunction (α : Forms A p) (z : ℝ × M) :
    (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] Fib := timeWedge (θ z.1 • raw c hc α.val z.2)

theorem insert_chart (α : Forms A p) (j : A.Index) {z : ℝ × E}
    (hz : z ∈ ((D₀).chart j).target) :
    coordinate D₀ (cylinderSection c hc (insertFunction c hc A θ α)) j z=
    thomFunction θ (coordinate A α.val j) z := by
  obtain ⟨t,x⟩ := z
  rw [total_coordinate c hc A _ j t ((chart_target c hc A j (t,x)).mp hz)]
  unfold insertFunction thomFunction
  rw [change_wedge,map_smul]
  rfl

def insertForm (α : S₀ p) : S₁ (p+1) := by
  refine ⟨⟨cylinderSection c hc (insertFunction c hc A θ α.val),?_⟩,?_⟩
  · intro j
    have h : ContDiffOn ℝ ∞ (thomFunction θ (coordinate A α.val.val j)) ((D₀).chart j).target :=
      (timeWedge (E:=E) (F:=Fib) (p:=p)).contDiff.comp_contDiffOn
        ((θ.contDiff.comp contDiff_fst).contDiffOn.smul
          ((α.val.property j).comp contDiff_snd.contDiffOn
            (fun z hz ↦ (chart_target c hc A j z).mp hz)))
    exact h.congr (fun _ hz ↦ insert_chart c hc A θ α.val j hz)
  · obtain ⟨K,hK,_,hα⟩ := α.property
    refine ⟨tsupport θ ×ˢ K,θ.hasCompactSupport.prod hK,
      prod_mono θ.tsupport_subset (subset_univ _),?_⟩
    rintro ⟨t,x⟩ hn
    have h : timeWedge (θ t • raw c hc α.val.val x)=0 := by
      by_cases ht : t ∈ tsupport θ
      · simp [show raw c hc α.val.val x=0 from hα x (fun h ↦ hn ⟨ht,h⟩ )]
      simp [image_eq_zero_of_notMem_tsupport ht]
    exact h

def insertLM (p : ℕ) : S₀ p →ₗ[ℂ] S₁ (p+1) where
  toFun := insertForm c hc A θ
  map_add' α β := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    let a := raw c hc α.val.val z.2
    let b := raw c hc β.val.val z.2
    change timeWedge (θ z.1 • (a+b))=timeWedge (θ z.1 • a)+timeWedge (θ z.1 • b)
    rw [smul_add,map_add]
  map_smul' a α := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    let f := raw c hc α.val.val z.2
    change timeWedge (θ z.1 • (a • f))=a • timeWedge (θ z.1 • f)
    rw [smul_comm,timeWedge_complex_smul]

theorem push_insert (hθ : (∫ s in (0:ℝ)..1,θ s)=1) (α : S₀ p) :
    push c hc A p (insertLM c hc A θ p α)=α := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let f := raw c hc α.val.val x
  change (∫ t in (0:ℝ)..1,timeContraction (timeWedge (θ t • f)))=f
  simp_rw [timeContraction_timeWedge]
  rw [intervalIntegral.integral_smul_const,hθ,one_smul]

end ANNS.FlatCylinder
