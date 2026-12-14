module

public import ANNS.ChapterI.CylinderPrimalIntegral

/-! # I.8.46. The flat de Rham complex with support compact in a given region. -/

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


def supported (U : Set M) (p : ℕ) : Submodule ℂ (Forms A p) where
  carrier := {α | ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∀ x,x ∉ K → α.val x=0}
  zero_mem' := ⟨∅,isCompact_empty,empty_subset _,fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro α β ⟨K,hK,hU,ha⟩ ⟨L,hL,hV,hb⟩
    refine ⟨K ∪ L,hK.union hL,union_subset hU hV,?_⟩
    intro x hx
    change α.val x+β.val x=0
    rw [ha x (fun h ↦ hx (Or.inl h)),hb x (fun h ↦ hx (Or.inr h)),add_zero]
  smul_mem' := by
    rintro a α ⟨K,hK,hU,ha⟩
    refine ⟨K,hK,hU,?_⟩
    intro x hx
    change a • α.val x=0
    rw [ha x hx,smul_zero]

theorem flat_d_chart (α : Forms A p) (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A (FlatPrimalDeRham.d c hc A p α).val j y=extDeriv (coordinate A α.val j) y := by
  change coordinate A (smoothD A (c.nativePrimalConnection hc A) α).val j y=_
  rw [smoothD_coordinate A (c.nativePrimalConnection hc A) α j hy,c.nativePrimal_localD hc A]

theorem zero_chart (j : A.Index) (y : E) :
    coordinate A (0 : Forms A p).val j y=0 :=
  (coordinateFormLM (p:=p) A j y).map_zero

variable [T2Space M] (U : Set M)

theorem supported_d (α : supported c hc A U p) :
    FlatPrimalDeRham.d c hc A p α.val ∈ supported c hc A U (p+1) := by
  obtain ⟨K,hK,hU,hα⟩ := α.property
  refine ⟨K,hK,hU,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hj' := (A.chart j).map_source hj
  apply coordinate_injective_at A _ (0 : Forms A (p+1)).val j hj
  rw [flat_d_chart c hc A _ _ hj',← map_zero (FlatPrimalDeRham.d c hc A p),
    flat_d_chart c hc A _ _ hj']
  apply Filter.EventuallyEq.extDeriv_eq
  have h : (A.chart j).symm (A.chart j x) ∈ Kᶜ := by rwa [(A.chart j).left_inv hj]
  filter_upwards [((A.chart j).continuousAt_symm hj').preimage_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds h)] with y hy
  change coordinate A (baseSection c hc (raw c hc α.val.val)) j y=
    coordinate A (baseSection c hc (raw c hc (0 : Forms A p).val)) j y
  rw [horizontal_coordinate,horizontal_coordinate]
  exact congrArg _ (hα _ hy)

def compactD (p : ℕ) : supported c hc A U p →ₗ[ℂ] supported c hc A U (p+1) :=
  ((FlatPrimalDeRham.d c hc A p).comp (supported c hc A U p).subtype).codRestrict _
    (supported_d c hc A U)

theorem compactD_square (p : ℕ) (α : supported c hc A U p) :
    compactD c hc A U (p+1) (compactD c hc A U p α)=0 :=
  Subtype.ext (FlatPrimalDeRham.d_square c hc A p α.val)

end ANNS.FlatCylinder
