module

public import ANNS.ChapterI.FullChartOrientation
public import ANNS.ChapterI.StandardCubeCurrentClasses

/-! # The intrinsic cube integration class generates native LF-current cohomology

The chart equivalence is continuous and commutes with the actual derivative.
Its transpose transports the standard Bochner integration current to the
intrinsic integration current of the oriented manifold. The induced map on
actual kernel/range quotients is bijective, including dimension zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.ChartCompactForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def equalDomain (U V : Opens E) (h : U=V) (p : ℕ) :
    CompactDeRham.Space (F := ℂ) U p ≃L[ℂ] CompactDeRham.Space (F := ℂ) V p :=
  h ▸ ContinuousLinearEquiv.refl ℂ _

theorem equalDomain_apply (U V : Opens E) (h : U=V) (p : ℕ)
    (η : CompactDeRham.Space (F := ℂ) U p) (x : E) : equalDomain U V h p η x=η x := by
  subst V
  rfl

theorem equalDomain_d (U V : Opens E) (h : U=V) (p : ℕ)
    (η : CompactDeRham.Space (F := ℂ) U p) :
    equalDomain U V h (p+1) (CompactDeRham.d U p η)=
      CompactDeRham.d V p (equalDomain U V h p η) := by
  subst V
  rfl

end ANNS.ChartCompactForms

namespace ANNS.FullChart
open ChartScalarReconstruction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : c.source=univ) (ht : targetOpen c=CompactCube.standardDomain n)
    (K : CompactExhaustion M)

local instance instCubeChartIntegrationAdd : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instCubeChartIntegrationModule : ∀ p,Module ℂ (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instCubeChartIntegrationTopology : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance

def cubeTests (p : ℕ) : ManifoldCompactDeRham.Space A K p ≃L[ℂ]
    CompactDeRham.Space (F := ℂ) (CompactCube.standardDomain n) p :=
  (ChartCompactForms.continuousEquiv A c hc hs K).trans
    (ChartCompactForms.equalDomain _ _ ht p)

omit [T2Space M] in
theorem cubeTests_apply (p : ℕ) (f : ManifoldCompactDeRham.Space A K p) (y : Fin n → ℝ) :
    cubeTests A c hc hs ht K p f y=ChartCompactForms.toTest A c hc hs K f y :=
  ChartCompactForms.equalDomain_apply _ _ ht p _ y

theorem cubeTests_d (p : ℕ) (f : ManifoldCompactDeRham.Space A K p) :
    cubeTests A c hc hs ht K (p+1) (ManifoldCurrents.testDifferential A K p f)=
      ExteriorDerivative.testD (Fin n → ℝ) ℂ p (CompactCube.standardDomain n)
        (cubeTests A c hc hs ht K p f) := by
  change ChartCompactForms.equalDomain _ _ ht (p+1)
    (ChartCompactForms.continuousEquiv A c hc hs K (ManifoldCompactDeRham.d A K p f))=_
  rw [ChartCompactForms.continuousEquiv_d,ChartCompactForms.equalDomain_d]
  rfl

theorem cubeTests_symm_d (p : ℕ)
    (η : CompactDeRham.Space (F := ℂ) (CompactCube.standardDomain n) p) :
    (cubeTests A c hc hs ht K (p+1)).symm
      (ExteriorDerivative.testD (Fin n → ℝ) ℂ p (CompactCube.standardDomain n) η)=
        ManifoldCurrents.testDifferential A K p ((cubeTests A c hc hs ht K p).symm η) := by
  apply (cubeTests A c hc hs ht K (p+1)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,cubeTests_d,ContinuousLinearEquiv.apply_symm_apply]

def cubeCurrentCohomology (p : ℕ) :
    EuclideanCurrents.Cohomology (F := ℂ) (CompactCube.standardDomain n) p ≃ₗ[ℂ]
      ManifoldCurrents.Cohomology A K p :=
  ContinuousDualComplex.cohomologyEquiv (ManifoldCurrents.testDifferential A K)
    (fun p ↦ ExteriorDerivative.testD (Fin n → ℝ) ℂ p (CompactCube.standardDomain n))
    (ManifoldCurrents.testDifferential_square A K)
    (fun p ↦ ExteriorDerivative.testD_comp_testD (Fin n → ℝ) ℂ p (CompactCube.standardDomain n))
    (fun p ↦ (cubeTests A c hc hs ht K p).toContinuousLinearMap)
    (fun p f ↦ (cubeTests_d A c hc hs ht K p f).symm)
    (fun p ↦ (cubeTests A c hc hs ht K p).symm.toContinuousLinearMap)
    (fun p η ↦ (cubeTests_symm_d A c hc hs ht K p η).symm)
    (fun p η ↦ (cubeTests A c hc hs ht K p).apply_symm_apply η)
    (fun p f ↦ (cubeTests A c hc hs ht K p).symm_apply_apply f) p

def cubeIntegralCurrent (ℓ : StrongDual ℂ ℂ) : ManifoldCurrents.Current A K n :=
  (CompactCube.standardConstantCurrent ℂ n ℓ).comp
    (cubeTests A c hc hs ht K n).toContinuousLinearMap

theorem cubeIntegralCurrent_closed (ℓ : StrongDual ℂ ℂ) :
    cubeIntegralCurrent A c hc hs ht K ℓ ∈ ManifoldCurrents.cycles A K n :=
  ContinuousDualComplex.transpose_mem_cycles (ManifoldCurrents.testDifferential A K)
    (fun p ↦ ExteriorDerivative.testD (Fin n → ℝ) ℂ p (CompactCube.standardDomain n))
    (fun p ↦ (cubeTests A c hc hs ht K p).toContinuousLinearMap)
    (fun p f ↦ (cubeTests_d A c hc hs ht K p f).symm) n
    ⟨_,CompactCube.standardConstantCurrent_mem_cycles ℂ n ℓ⟩

def cubeIntegralClass (ℓ : StrongDual ℂ ℂ) : ManifoldCurrents.Cohomology A K n :=
  ManifoldCurrents.classOf A K n ⟨_,cubeIntegralCurrent_closed A c hc hs ht K ℓ⟩

theorem cubeIntegralClass_eq (ℓ : StrongDual ℂ ℂ) :
    cubeIntegralClass A c hc hs ht K ℓ=
      cubeCurrentCohomology A c hc hs ht K n (CompactCube.standardConstantClass ℂ n ℓ) := rfl

theorem cubeIntegralClass_bijective : Bijective (cubeIntegralClass A c hc hs ht K) :=
  (cubeCurrentCohomology A c hc hs ht K n).bijective.comp
    (CompactCube.standardConstantClass_bijective ℂ n)

variable [SigmaCompactSpace M]

theorem cubeIntegralCurrent_eq_intrinsic (ℓ : StrongDual ℂ ℂ) :
    cubeIntegralCurrent A c hc hs ht K ℓ=
      ℓ.comp (integrationCurrent c A hc hs (Pi.basisFun ℝ (Fin n)) volume K) := by
  apply ContinuousLinearMap.ext
  intro f
  change ℓ (CompactCube.standardIntegralCLM ℂ n (cubeTests A c hc hs ht K n f))=_
  rw [CompactCube.standardIntegralCLM_eq_integral]
  change ℓ (∫ y,(cubeTests A c hc hs ht K n f) y (Pi.basisFun ℝ (Fin n)))=
    ℓ (integrationCurrent c A hc hs (Pi.basisFun ℝ (Fin n)) volume K f)
  rw [integrationCurrent_apply]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y ↦ congrArg
    (fun a : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℂ ↦ a (Pi.basisFun ℝ (Fin n)))
      (cubeTests_apply A c hc hs ht K n f y))

end ANNS.FullChart
