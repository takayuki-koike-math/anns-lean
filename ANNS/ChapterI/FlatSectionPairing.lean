module

public import ANNS.ChapterI.FlatGaugeLF
public import ANNS.ChapterI.FullChartOrientation
public import ANNS.ChapterI.FiniteCoefficientBidual

/-! # Pairing a native flat section with actual dual-valued test forms

The pairing is fiberwise evaluation on the previously constructed smooth
parallel section. Its smoothness and compact support are proved, so it may
be integrated by the existing intrinsic manifold integration current.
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
open ManifoldSimplexCurrents ManifoldExteriorDerivative ChartScalarReconstruction

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ}

local instance instFlatPairModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatPairModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatPairModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatPairFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance instFlatPairScalarGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFlatPairScalarComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFlatPairScalarReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFlatPairScalarFiber (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def flatPairSection (v : Fin r → ℂ)
    (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p) :
    Section (E := E) (M := M) p := fun x ↦
  ((NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ) v).restrictScalars ℝ).compContinuousAlternatingMap
    (c.flatForm hc η x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem flatPairSection_apply (v : Fin r → ℂ)
    (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (x : M) (w : Fin p → TangentSpace 𝓘(ℝ,E) x) :
    c.flatPairSection hc v η x w=η x w (c.nativeFlatSection (E := E) hc v x) := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem flatPairSection_coordinate (v : Fin r → ℂ)
    (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (a : OpenPartialHomeomorph M E) (y : E) :
    coordinate a (c.flatPairSection hc v η) y=
      ((NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ) v).restrictScalars ℝ).compContinuousAlternatingMap
        (c.flatCoordinate hc a η y) := rfl

theorem flatPairSection_smooth (v : Fin r → ℂ) (f : BundleConnection.Forms A p)
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (coordinate a (c.flatPairSection hc v ((A.formCover (Fin p)).glue f))) a.target := by
  let L := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E
    ((Fin r → ℂ) →L[ℂ] ℂ) ℂ (Fin p) ((NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ) v).restrictScalars ℝ)
  exact L.contDiff.comp_contDiffOn (c.flatCoordinate_smooth hc A a ha f)

def flatPairForm (v : Fin r → ℂ) (f : BundleConnection.Forms A p) : SmoothForms (m := p) D :=
  ofScalarSection D (c.flatPairSection hc v ((A.formCover (Fin p)).glue f))
    (fun j ↦ c.flatPairSection_smooth hc A v f (D.chart j) (D.modelCover.chart_smooth j))

theorem flatPairForm_scalar (v : Fin r → ℂ) (f : BundleConnection.Forms A p) :
    scalarForm D (c.flatPairForm hc A D v f)=c.flatPairSection hc v ((A.formCover (Fin p)).glue f) :=
  scalarForm_ofScalarSection D _ _

theorem flatPairForm_supported (v : Fin r → ℂ) (f : BundleConnection.Forms A p)
    {S : Set M} (hf : f ∈ (A.formCover (Fin p)).supported S) :
    c.flatPairForm hc A D v f ∈ (D.formCover (Fin p)).supported S := by
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarForm D (c.flatPairForm hc A D v f) x=0
  rw [c.flatPairForm_scalar]
  ext w
  rw [c.flatPairSection_apply]
  change ((A.formCover (Fin p)).globalEvaluation x f) w (c.nativeFlatSection (E := E) hc v x)=0
  rw [hf x hx]
  rfl

def flatPairTest (K : CompactExhaustion M) (v : Fin r → ℂ) (f : FlatBundleCurrents.Tests A K p) :
    ManifoldCompactDeRham.Space D K p :=
  ⟨c.flatPairForm hc A D v f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact ⟨S,hS,c.flatPairForm_supported hc A D v f.val hf⟩⟩

theorem flatPairTest_chart (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : a.source=univ)
    (K : CompactExhaustion M) (v : Fin r → ℂ) (f : FlatBundleCurrents.Tests A K p)
    (y : E) (w : Fin p → E) :
    ChartCompactForms.toTest D a ha hs K (c.flatPairTest hc A D K v f) y w=
      c.flatToTest hc A a ha hs K f y w v := by
  by_cases hy : y ∈ a.target
  · change toOpenForm a ha D (c.flatPairForm hc A D v f.val) y w=c.flatToOpen hc A a ha f.val y w v
    rw [toOpenForm_apply a ha D _ hy,c.flatPairForm_scalar,c.flatToOpen_apply hc A a ha _ hy]
    rfl
  · rw [(ChartCompactForms.toTest D a ha hs K (c.flatPairTest hc A D K v f)).zero_on_compl hy,
      (c.flatToTest hc A a ha hs K f).zero_on_compl hy]
    rfl

end ANNS.CousinData.Cocycle
