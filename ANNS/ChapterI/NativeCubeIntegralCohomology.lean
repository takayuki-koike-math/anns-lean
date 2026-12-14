module

public import ANNS.ChapterI.CubeChartIntegration
public import ANNS.ChapterI.CompactCubeIntegralCohomology
public import ANNS.ChapterI.ManifoldCompactCube

/-! # I.8.47: the intrinsic integral is the native compact cohomology isomorphism

The map is identified on every closed representative with the already
constructed oriented-manifold integration current. Hence integral zero is
equivalent to exactness, and integral one gives a nonzero generator. Full
charts are supplied by actual diffeomorphisms, without an atlas premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.FullChart
open ChartScalarReconstruction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : c.source=univ) (ht : targetOpen c=CompactCube.standardDomain n)
    (K : CompactExhaustion M)

local instance instNativeCubeIntegralCyclesAdd (p : ℕ) :
    AddCommGroup (CompactDeRham.cycles (F := ℂ) (CompactCube.standardDomain n) p) :=
  (CompactDeRham.cycles (F := ℂ) (CompactCube.standardDomain n) p).addCommGroup
local instance instNativeCubeIntegralCyclesModule (p : ℕ) :
    Module ℂ (CompactDeRham.cycles (F := ℂ) (CompactCube.standardDomain n) p) :=
  (CompactDeRham.cycles (F := ℂ) (CompactCube.standardDomain n) p).module

def compactCyclesEquiv (p : ℕ) : ManifoldCompactDeRham.cycles A K p ≃ₗ[ℂ]
    CompactDeRham.cycles (F := ℂ) (CompactCube.standardDomain n) p where
  toFun η := ⟨cubeTests A c hc hs ht K p η.val,by
    change ExteriorDerivative.testD _ _ p _ (cubeTests A c hc hs ht K p η.val)=0
    rw [← cubeTests_d,show ManifoldCurrents.testDifferential A K p η.val=0 from η.property,map_zero]⟩
  invFun η := ⟨(cubeTests A c hc hs ht K p).symm η.val,by
    change ManifoldCurrents.testDifferential A K p ((cubeTests A c hc hs ht K p).symm η.val)=0
    rw [← cubeTests_symm_d,show ExteriorDerivative.testD _ _ p _ η.val=0 from η.property,map_zero]⟩
  left_inv η := Subtype.ext ((cubeTests A c hc hs ht K p).symm_apply_apply η.val)
  right_inv η := Subtype.ext ((cubeTests A c hc hs ht K p).apply_symm_apply η.val)
  map_add' η ζ := Subtype.ext ((cubeTests A c hc hs ht K p).map_add η.val ζ.val)
  map_smul' z η := Subtype.ext ((cubeTests A c hc hs ht K p).map_smul z η.val)

theorem compactCyclesEquiv_boundaries (p : ℕ) :
    (ManifoldCompactDeRham.boundaries A K p).map (compactCyclesEquiv A c hc hs ht K p).toLinearMap=
      CompactDeRham.boundaries (F := ℂ) (CompactCube.standardDomain n) p := by
  cases p with
  | zero => exact Submodule.map_bot _
  | succ p =>
    apply le_antisymm
    · rintro _ ⟨η,⟨f,rfl⟩,rfl⟩
      refine ⟨cubeTests A c hc hs ht K p f,?_⟩
      apply Subtype.ext
      exact (cubeTests_d A c hc hs ht K p f).symm
    · rintro _ ⟨η,rfl⟩
      refine ⟨ManifoldCompactDeRham.boundary A K p ((cubeTests A c hc hs ht K p).symm η),⟨_,rfl⟩,?_⟩
      apply Subtype.ext
      change cubeTests A c hc hs ht K (p+1)
        (ManifoldCurrents.testDifferential A K p ((cubeTests A c hc hs ht K p).symm η))=_
      rw [cubeTests_d,ContinuousLinearEquiv.apply_symm_apply]
      rfl

def compactCohomologyEquiv (p : ℕ) : ManifoldCompactDeRham.Cohomology A K p ≃ₗ[ℂ]
    CompactDeRham.Cohomology (F := ℂ) (CompactCube.standardDomain n) p :=
  Submodule.Quotient.equiv _ _ (compactCyclesEquiv A c hc hs ht K p)
    (compactCyclesEquiv_boundaries A c hc hs ht K p)

def compactIntegralEquiv : ManifoldCompactDeRham.Cohomology A K n ≃ₗ[ℂ] ℂ :=
  (compactCohomologyEquiv A c hc hs ht K n).trans (CompactCube.standardTopEquiv ℂ n)

theorem compactIntegralEquiv_apply (η : ManifoldCompactDeRham.cycles A K n) :
    compactIntegralEquiv A c hc hs ht K (ManifoldCompactDeRham.classOf A K n η)=
      CompactCube.standardIntegralCLM ℂ n (cubeTests A c hc hs ht K n η.val) :=
  CompactCube.standardTopEquiv_classOf_integralCLM ℂ n (compactCyclesEquiv A c hc hs ht K n η)

variable [SigmaCompactSpace M]

theorem compactIntegralEquiv_intrinsic (η : ManifoldCompactDeRham.cycles A K n) :
    compactIntegralEquiv A c hc hs ht K (ManifoldCompactDeRham.classOf A K n η)=
      integrationCurrent c A hc hs (Pi.basisFun ℝ (Fin n)) volume K η.val := by
  rw [compactIntegralEquiv_apply]
  exact congrArg (fun T : ManifoldCurrents.Current A K n ↦ T η.val)
    (cubeIntegralCurrent_eq_intrinsic A c hc hs ht K (ContinuousLinearMap.id ℂ ℂ))

include ht in
theorem integral_zero_iff_boundary (η : ManifoldCompactDeRham.cycles A K n) :
    integrationCurrent c A hc hs (Pi.basisFun ℝ (Fin n)) volume K η.val=0 ↔
      η ∈ ManifoldCompactDeRham.boundaries A K n := by
  rw [← compactIntegralEquiv_intrinsic A c hc hs ht K η,
    ← (compactIntegralEquiv A c hc hs ht K).map_zero,
    (compactIntegralEquiv A c hc hs ht K).injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

include ht in
theorem exists_integral_representative (z : ℂ) :
    ∃ η : ManifoldCompactDeRham.cycles A K n,
      integrationCurrent c A hc hs (Pi.basisFun ℝ (Fin n)) volume K η.val=z := by
  obtain ⟨q,hq⟩ := (compactIntegralEquiv A c hc hs ht K).surjective z
  obtain ⟨η,rfl⟩ := ManifoldCompactDeRham.classOf_surjective A K n q
  exact ⟨η,(compactIntegralEquiv_intrinsic A c hc hs ht K η).symm.trans hq⟩

include ht in
theorem integral_one_nonzero (η : ManifoldCompactDeRham.cycles A K n)
    (hη : integrationCurrent c A hc hs (Pi.basisFun ℝ (Fin n)) volume K η.val=1) :
    ManifoldCompactDeRham.classOf A K n η ≠ 0 := by
  intro h
  have hz := congrArg (compactIntegralEquiv A c hc hs ht K) h
  rw [compactIntegralEquiv_intrinsic,map_zero,hη] at hz
  exact one_ne_zero hz

end ANNS.FullChart
