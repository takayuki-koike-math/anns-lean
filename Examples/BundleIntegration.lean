import ANNS.ChapterI.BundleFormIntegral
import ANNS.ChapterI.BundleKernelCurrents
import ANNS.ChapterI.BundleKernelClasses
import ANNS.ChapterI.FiniteFormKernel
import ANNS.ChapterI.SmoothBundleModelChange
import ANNS.ChapterI.FiniteBundleCover
import ANNS.ChapterI.SimplexPathReversal

/-! Concrete rank-two trivial bundles: actual tangent-form integration and a
locally L1 density acting continuously on the constructed bundle LF space. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set Function MeasureTheory Topology TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace BundleIntegrationExample

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def exhaustion : CompactExhaustion E := CompactExhaustion.choice E

def compactCover : ANNS.SmoothFunctions.CompactCover (univ : Set E) where
  sets := exhaustion E
  compact := (exhaustion E).isCompact
  subset _ := subset_univ _
  covers x _ := (exhaustion E).exists_mem x

def cover : ANNS.SmoothBundle.CoordinateCover (E := E) (r := 2) (Trivial E (Fin 2 → ℂ)) where
  Index := Unit
  countable := inferInstance
  chart _ := chartAt E (0 : E)
  chart_smooth _ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (0 : E)
  trivialization _ := Trivial.trivialization E (Fin 2 → ℂ)
  trivialization_mem _ := ⟨rfl⟩
  source_subset _ := subset_univ _
  covers x := ⟨(),mem_univ x⟩
  compact _ := compactCover E
  compact_locally _ := fun x _ ↦ (exhaustion E).exists_mem_nhds x

theorem oriented : ANNS.OrientedAtlasIntegral.OrientedCover (cover E).chart where
  smooth _ := IsManifold.chart_mem_maximalAtlas 0
  covers x := ⟨(),mem_univ x⟩
  positive := by
    intro i j y _
    change 0 < (fderiv ℝ (id : E → E) y).det
    rw [fderiv_id]
    change (0 : ℝ) < (LinearMap.id : E →ₗ[ℝ] E).det
    simp

abbrev Plane := (Fin 1 ⊕ Fin 1) → ℝ
def basis : Module.Basis (Fin 1 ⊕ Fin 1) ℝ Plane := Pi.basisFun ℝ _

-- These are actual dependent tangent forms with values in a genuine bundle.
example
    (α : ANNS.SmoothBundle.CoordinateCover.FormSection
      (E := Plane) (B := Trivial Plane (Fin 2 → ℂ)) (Fin 1))
    (η : ANNS.SmoothBundle.CoordinateCover.DualFormSection
      (E := Plane) (B := Trivial Plane (Fin 2 → ℂ)) (Fin 1))
    (hα : ∀ j,LocallyIntegrableOn ((cover Plane).formCoordinate α j) univ volume)
    (hη : ∀ j,ContinuousOn ((cover Plane).dualFormCoordinate η j) univ)
    (K L : Compacts Plane) (hK : ∀ x ∉ K,η x=0) (hL : ∀ x ∉ L,η x=0) :
    (cover Plane).formIntegral basis α η volume (oriented Plane) K=
      (cover Plane).formIntegral basis α η volume (oriented Plane) L :=
  (cover Plane).formIntegral_support_independent basis α η volume (oriented Plane) K L hα hη hK hL

def densityKernel (ρ : ℝ → ℂ) : (cover ℝ).Index → ℝ → ((Fin 2 → ℂ) →L[ℂ] ℂ) :=
  fun _ x ↦ ρ x • ContinuousLinearMap.proj (0 : Fin 2)

theorem densityKernel_compatible (ρ : ℝ → ℂ) :
    (cover ℝ).DensityKernelCompatible (densityKernel ρ) := by
  intro j k y _ v
  change (ρ y • (ContinuousLinearMap.proj (0 : Fin 2)))
      ((Trivial.trivialization ℝ (Fin 2 → ℂ)).coordChangeL ℂ
        (Trivial.trivialization ℝ (Fin 2 → ℂ)) y v)=
    (fderiv ℝ (id : ℝ → ℝ) y).det • (ρ y • ContinuousLinearMap.proj (0 : Fin 2)) v
  rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨mem_univ _,mem_univ _⟩,fderiv_id]
  rw [Trivialization.apply_mk_symm _ (mem_univ y)]
  change ρ y * v 0=(LinearMap.id : ℝ →ₗ[ℝ] ℝ).det • (ρ y * v 0)
  simp

theorem densityKernel_locallyIntegrable (ρ : ℝ → ℂ) (hρ : LocallyIntegrable ρ volume)
    (j : (cover ℝ).Index) :
    LocallyIntegrableOn (densityKernel ρ j) ((cover ℝ).chart j).target volume := by
  exact ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.proj (0 : Fin 2))).locallyIntegrableOn_comp
    (hρ.locallyIntegrableOn _)

def current (ρ : ℝ → ℂ) (hρ : LocallyIntegrable ρ volume) :
    StrongDual ℂ ((cover ℝ).TestSpace (exhaustion ℝ)) :=
  (cover ℝ).kernelCurrent (densityKernel ρ) volume (densityKernel_locallyIntegrable ρ hρ)
    (densityKernel_compatible ρ) (oriented ℝ) (exhaustion ℝ)

-- The genuine LF topology is used; continuity is not a separate premise.
example (ρ : ℝ → ℂ) (hρ : LocallyIntegrable ρ volume) : Continuous (current ρ hρ) :=
  (current ρ hρ).continuous

example (ρ : ℝ → ℂ) (hρ : LocallyIntegrable ρ volume)
    (K : Compacts ℝ) (f : (cover ℝ).TestSpace (exhaustion ℝ))
    (hf : f.val ∈ (cover ℝ).supported K) :
    current ρ hρ f=ANNS.OrientedAtlasIntegral.integral (cover ℝ).chart volume (oriented ℝ) K
      ((cover ℝ).kernelValue (densityKernel ρ) f.val) :=
  (cover ℝ).kernelCurrent_apply (densityKernel ρ) volume (densityKernel_locallyIntegrable ρ hρ)
    (densityKernel_compatible ρ) (oriented ℝ) (exhaustion ℝ) f K hf

end BundleIntegrationExample

namespace ActualFormBundleExample
open BundleIntegrationExample ANNS.ExteriorPairing

abbrev TestFiber := Form Plane ((Fin 2 → ℂ) →L[ℂ] ℂ) (Fin 1)
abbrev CoefficientFiber := Form Plane (Fin 2 → ℂ) (Fin 1)
abbrev rank := Module.finrank ℂ TestFiber
def model : TestFiber ≃L[ℂ] (Fin rank → ℂ) := formModelEquiv

def data : ANNS.SmoothBundle.ModelCoordinateCover (E := Plane) TestFiber (Trivial Plane TestFiber) where
  Index := Unit
  countable := inferInstance
  chart _ := chartAt Plane (0 : Plane)
  chart_smooth _ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Plane)) (n := ∞) (0 : Plane)
  trivialization _ := Trivial.trivialization Plane TestFiber
  trivialization_mem _ := ⟨rfl⟩
  source_subset _ := subset_univ _
  covers x := ⟨(),mem_univ x⟩
  compact _ := compactCover Plane
  compact_locally _ := fun x _ ↦ (exhaustion Plane).exists_mem_nhds x

local instance : TopologicalSpace (TotalSpace (Fin rank → ℂ) (Trivial Plane TestFiber)) :=
  ANNS.BundleModelChange.totalSpaceTopology TestFiber (Fin rank → ℂ) (Trivial Plane TestFiber)
local instance : FiberBundle (Fin rank → ℂ) (Trivial Plane TestFiber) :=
  ANNS.BundleModelChange.fiberBundle TestFiber (Fin rank → ℂ) (Trivial Plane TestFiber) model.toHomeomorph
local instance : VectorBundle ℂ (Fin rank → ℂ) (Trivial Plane TestFiber) :=
  ANNS.BundleModelChange.vectorBundle TestFiber (Fin rank → ℂ) (Trivial Plane TestFiber) model
local instance : VectorBundle ℝ (Fin rank → ℂ) (Trivial Plane TestFiber) :=
  ANNS.SmoothBundle.ModelCoordinateCover.realVectorBundle (B := Trivial Plane TestFiber) model
local instance : ContMDiffVectorBundle ∞ (Fin rank → ℂ) (Trivial Plane TestFiber) 𝓘(ℝ,Plane) :=
  ANNS.SmoothBundle.ModelCoordinateCover.smoothVectorBundle (B := Trivial Plane TestFiber) model

def cover : ANNS.SmoothBundle.CoordinateCover (E := Plane) (r := rank) (Trivial Plane TestFiber) :=
  data.toCoordinateCover model

def kernel (α : Plane → CoefficientFiber) : cover.Index → Plane → ((Fin rank → ℂ) →L[ℂ] ℂ) :=
  fun _ y ↦ finiteModelKernel basis (α y)

theorem kernel_compatible (α : Plane → CoefficientFiber) : cover.DensityKernelCompatible (kernel α) := by
  intro j k y _ v
  cases j
  cases k
  change finiteModelKernel basis (α y) ((cover.trivialization ()).coordChangeL ℂ
    (cover.trivialization ()) y v)=(fderiv ℝ (id : Plane → Plane) y).det • finiteModelKernel basis (α y) v
  rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨mem_univ _,mem_univ _⟩,
    Trivialization.apply_mk_symm _ (mem_univ y),fderiv_id]
  change finiteModelKernel basis (α y) v=(LinearMap.id : Plane →ₗ[ℝ] Plane).det •
    finiteModelKernel basis (α y) v
  simp

theorem kernel_locallyIntegrable (α : Plane → CoefficientFiber) (hα : LocallyIntegrable α volume)
    (j : cover.Index) : LocallyIntegrableOn (kernel α j) (cover.chart j).target volume :=
  finiteModelKernel_locallyIntegrable basis (hα.locallyIntegrableOn _)

def current (α : Plane → CoefficientFiber) (hα : LocallyIntegrable α volume) :
    StrongDual ℂ (cover.TestSpace (exhaustion Plane)) :=
  cover.kernelCurrent (kernel α) volume (kernel_locallyIntegrable α hα) (kernel_compatible α)
    (oriented Plane) (exhaustion Plane)

def test (β : Plane → TestFiber) (hβ : ContDiff ℝ ∞ β) (hs : HasCompactSupport β) :
    cover.TestSpace (exhaustion Plane) :=
  cover.localizedTest () (fun y ↦ model (β y))
    ((model.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hβ)
    (hs.comp_left (map_zero model)) (subset_univ _)

-- This is the strong dual of actual compact smooth one-form bundle sections.
-- Its value is exactly the genuine vector/dual exterior integral.
theorem current_test (α : Plane → CoefficientFiber) (hα : LocallyIntegrable α volume)
    (β : Plane → TestFiber) (hβ : ContDiff ℝ ∞ β) (hs : HasCompactSupport β) :
    current α hα (test β hβ hs)=∫ y,wedgeAlgebraic (α y) (β y) basis := by
  rw [current,test,cover.kernelCurrent_localizedTest_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y ↦ finiteModelKernel_apply basis (α y) (β y))

theorem current_eq_iff (α β : Plane → CoefficientFiber)
    (hα : LocallyIntegrable α volume) (hβ : LocallyIntegrable β volume) :
    current α hα=current β hβ ↔ α =ᵐ[volume] β := by
  have hi := cover.kernelCurrent_eq_iff_ae volume (oriented Plane) (exhaustion Plane)
    (kernel α) (kernel β) (kernel_locallyIntegrable α hα) (kernel_locallyIntegrable β hβ)
    (kernel_compatible α) (kernel_compatible β)
  constructor
  · intro h
    have he := hi.mp h ()
    change kernel α () =ᵐ[volume.restrict univ] kernel β () at he
    rw [Measure.restrict_univ] at he
    filter_upwards [he] with y hy
    exact finiteModelKernel_injective basis hy
  · intro h
    apply hi.mpr
    intro j
    change kernel α j =ᵐ[volume.restrict univ] kernel β j
    rw [Measure.restrict_univ]
    filter_upwards [h] with y hy
    simp only [kernel,hy]

end ActualFormBundleExample

namespace BundleIntegrationExample

-- Equality of genuine rank-two bundle currents recovers the original scalar density.
theorem current_eq_iff (ρ σ : ℝ → ℂ) (hρ : LocallyIntegrable ρ volume)
    (hσ : LocallyIntegrable σ volume) :
    current ρ hρ=current σ hσ ↔ ρ =ᵐ[volume] σ := by
  let a : (cover ℝ).integrableKernels volume :=
    ⟨densityKernel ρ,densityKernel_locallyIntegrable ρ hρ,densityKernel_compatible ρ⟩
  let b : (cover ℝ).integrableKernels volume :=
    ⟨densityKernel σ,densityKernel_locallyIntegrable σ hσ,densityKernel_compatible σ⟩
  constructor
  · intro h
    have he := ((cover ℝ).kernelCurrentLinear_eq_iff_ae volume (oriented ℝ) (exhaustion ℝ) a b).mp h ()
    change densityKernel ρ () =ᵐ[volume.restrict univ] densityKernel σ () at he
    rw [Measure.restrict_univ] at he
    filter_upwards [he] with y hy
    have hh := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ L (fun _ ↦ 1)) hy
    simpa [densityKernel] using hh
  · intro h
    apply ((cover ℝ).kernelCurrentLinear_eq_iff_ae volume (oriented ℝ) (exhaustion ℝ) a b).mpr
    intro j
    change densityKernel ρ j =ᵐ[volume.restrict univ] densityKernel σ j
    rw [Measure.restrict_univ]
    filter_upwards [h] with y hy
    simp only [densityKernel,hy]

-- A compact smooth vector test really gives its ordinary unweighted coordinate integral.
example (ρ : ℝ → ℂ) (hρ : LocallyIntegrable ρ volume)
    (φ : ℝ → Fin 2 → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    current ρ hρ ((cover ℝ).localizedTest () φ hφ hs (subset_univ _))=
      ∫ y,ρ y * φ y 0 :=
  (cover ℝ).kernelCurrent_localizedTest_integral (densityKernel ρ) volume
    (densityKernel_locallyIntegrable ρ hρ) (densityKernel_compatible ρ)
    (oriented ℝ) (exhaustion ℝ) () φ hφ hs (subset_univ _)

-- The actual complementary exterior form can be recovered from finite complex coordinates.
example (η : ANNS.ExteriorPairing.Form Plane ((Fin 2 → ℂ) →L[ℂ] ℂ) (Fin 1)) :
    ANNS.ExteriorPairing.formModelEquiv.symm (ANNS.ExteriorPairing.formModelEquiv η)=η :=
  ANNS.ExteriorPairing.formModelEquiv_symm_apply η

example (α : ANNS.ExteriorPairing.Form Plane (Fin 2 → ℂ) (Fin 1))
    (η : ANNS.ExteriorPairing.Form Plane ((Fin 2 → ℂ) →L[ℂ] ℂ) (Fin 1)) :
    ANNS.ExteriorPairing.finiteModelKernel basis α (ANNS.ExteriorPairing.formModelEquiv η)=
      ANNS.ExteriorPairing.wedgeAlgebraic α η basis :=
  ANNS.ExteriorPairing.finiteModelKernel_apply basis α η

end BundleIntegrationExample

namespace BundleIntegrationExample
open ANNS.SmoothSimplexCurrents

def lineSegment : NearSimplex ℝ 1 where
  map x := x 0
  neighborhood := univ
  isOpen := isOpen_univ
  contains := subset_univ _
  smooth := by apply ContDiff.contDiffOn; fun_prop

example (x : Fin 1 → ℝ) : (reparametrize lineSegment reverseInterval).map x=1-x 0 := rfl

-- This changes the actual parametrization x to 1 - x, including its derivative.
example : ANNS.SmoothSimplexCurrents.current (reparametrize lineSegment reverseInterval)=
    -ANNS.SmoothSimplexCurrents.current lineSegment := current_reverse_path lineSegment

end BundleIntegrationExample
