module

public import ANNS.ChapterI.FlatGaugeDifferential
public import ANNS.ChapterI.ChartCompactForms

/-! # Compact support in the actual flat-bundle chart comparison

Forward support is bounded by the chart image of the original compact set;
inverse support by its inverse image. Extension by zero is proved smooth
across the chart boundary. These are actual test spaces, not abstract models.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection ChartCompactForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : a.source=univ) {p : ℕ}

local instance instFlatGaugeCompactModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeCompactModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeCompactModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeCompactFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

theorem flatCoordinates_zero_outside (f : Forms A p) {S : Set M}
    (hf : f ∈ (A.formCover (Fin p)).supported S) {y : E} (hy : y ∉ a '' S) :
    c.flatToOpen hc A a ha f y=0 := by
  by_cases hyt : y ∈ a.target
  · have hn : a.symm y ∉ S := fun h ↦ hy ⟨a.symm y,h,a.right_inv hyt⟩
    rw [c.flatToOpen_apply hc A a ha f hyt]
    change c.flatFiberCoordinate hc a y ((A.formCover (Fin p)).globalEvaluation (a.symm y) f)=0
    rw [hf _ hn,map_zero]
  · exact OpenEuclideanForms.apply_notMem (targetOpen a) _ hyt

include hs in
theorem flatCoordinates_tsupport (f : Forms A p) {S : Set M} (hS : IsCompact S)
    (hf : f ∈ (A.formCover (Fin p)).supported S) :
    tsupport (c.flatToOpen hc A a ha f : E → _) ⊆ a '' S := by
  apply closure_minimal _ (hS.image (globalChart_continuous a hs)).isClosed
  intro y hy
  by_contra hn
  exact hy (c.flatCoordinates_zero_outside hc A a ha f hf hn)

include hs in
theorem flatCoordinates_contDiff (f : Forms A p) {S : Set M} (hS : IsCompact S)
    (hf : f ∈ (A.formCover (Fin p)).supported S) :
    ContDiff ℝ ∞ (c.flatToOpen hc A a ha f : E → _) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ a.target
  · exact ((c.flatCoordinate_smooth hc A a ha f).contDiffAt (a.open_target.mem_nhds hy)).congr_of_eventuallyEq
      (OpenEuclideanForms.pack_eventuallyEq (targetOpen a) _ (c.flatCoordinate_smooth hc A a ha f) hy)
  · have hn : y ∉ a '' S := by
      rintro ⟨x,_,rfl⟩
      exact hy (a.map_source (hs ▸ mem_univ x))
    have he : (c.flatToOpen hc A a ha f : E → _)=ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(hS.image (globalChart_continuous a hs)).isClosed.isOpen_compl.mem_nhds hn] with z hz
      exact c.flatCoordinates_zero_outside hc A a ha f hf hz
    exact contDiffAt_const.congr_of_eventuallyEq he

def flatToTest (K : CompactExhaustion M) (f : FlatBundleCurrents.Tests A K p) :
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p :=
  ⟨c.flatToOpen hc A a ha f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact c.flatCoordinates_contDiff hc A a ha hs f.val hS hf,
  by
    obtain ⟨S,hS,hf⟩ := f.property
    exact (hS.image (globalChart_continuous a hs)).of_isClosed_subset (isClosed_tsupport _)
      (c.flatCoordinates_tsupport hc A a ha hs f.val hS hf),
  by
    obtain ⟨S,hS,hf⟩ := f.property
    intro y hy
    obtain ⟨x,_,rfl⟩ := c.flatCoordinates_tsupport hc A a ha hs f.val hS hf hy
    exact a.map_source (hs ▸ mem_univ x)⟩

def flatTestToOpen (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) :
    OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p :=
  ⟨θ,θ.contDiff.contDiffOn,fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (θ.tsupport_subset h))⟩

theorem flatReconstruct_supported
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) :
    c.flatFromOpen hc A a ha hs (flatTestToOpen a θ) ∈
      (A.formCover (Fin p)).supported (a.symm '' tsupport θ) := by
  intro x hx
  have hn : a x ∉ tsupport θ := fun h ↦ hx ⟨a x,h,a.left_inv (hs ▸ mem_univ x)⟩
  change (A.formCover (Fin p)).glue (c.flatFromOpen hc A a ha hs (flatTestToOpen a θ)) x=0
  rw [c.flatFromOpen_glue]
  ext v z
  change θ (a x) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)) (c.nativeFlatEquiv hc x z)=0
  rw [image_eq_zero_of_notMem_tsupport hn]
  rfl

def flatFromTest (K : CompactExhaustion M)
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) :
    FlatBundleCurrents.Tests A K p :=
  ⟨c.flatFromOpen hc A a ha hs (flatTestToOpen a θ),a.symm '' tsupport θ,
    θ.hasCompactSupport.image_of_continuousOn (a.continuousOn_symm.mono θ.tsupport_subset),
    c.flatReconstruct_supported hc A a ha hs θ⟩

theorem flatToTest_fromTest (K : CompactExhaustion M)
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) :
    c.flatToTest hc A a ha hs K (c.flatFromTest hc A a ha hs K θ)=θ := by
  apply TestFunction.ext
  intro y
  change c.flatToOpen hc A a ha (c.flatFromOpen hc A a ha hs (flatTestToOpen a θ)) y=θ y
  rw [c.flatToOpen_fromOpen]
  rfl

theorem flatFromTest_toTest (K : CompactExhaustion M) (f : FlatBundleCurrents.Tests A K p) :
    c.flatFromTest hc A a ha hs K (c.flatToTest hc A a ha hs K f)=f := by
  apply Subtype.ext
  exact c.flatFromOpen_toOpen hc A a ha hs f.val

def flatTestEquiv (K : CompactExhaustion M) : FlatBundleCurrents.Tests A K p ≃ₗ[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p :=
  { toFun := c.flatToTest hc A a ha hs K
    invFun := c.flatFromTest hc A a ha hs K
    left_inv := c.flatFromTest_toTest hc A a ha hs K
    right_inv := c.flatToTest_fromTest hc A a ha hs K
    map_add' := fun f g ↦ TestFunction.ext (fun y ↦ congrArg (fun θ ↦ θ y)
      ((c.flatToOpenLM hc A a ha).map_add f.val g.val))
    map_smul' := fun z f ↦ TestFunction.ext (fun y ↦ congrArg (fun θ ↦ θ y)
      ((c.flatToOpenLM hc A a ha).map_smul z f.val)) }

end ANNS.CousinData.Cocycle
