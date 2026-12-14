module

public import ANNS.ChapterI.ChartTestContinuity

/-! # Full-chart reconstruction is LF-continuous

The inverse coordinate map takes a fixed Euclidean support S to c.symm(S).
Scalar tangent evaluations and the Frechet closed graph theorem prove fixed
stage continuity. The native LF universal property then gives the actual
topological identification, not just an algebraic cochain equivalence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.ChartCompactForms
open ManifoldExteriorDerivative ManifoldSimplexCurrents ChartScalarReconstruction ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : c.source=univ) (K : CompactExhaustion M) {p : ℕ}

local instance instChartReconstructionContinuity1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartReconstructionContinuity2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartReconstructionContinuity3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartReconstructionContinuity4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def fromSupportedLM (S : Compacts E) (hS : (S : Set E) ⊆ c.target) :
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) S →ₗ[ℂ]
      (A.formCover (Fin p)).supported (c.symm '' (S : Set E)) :=
  (((A.formCover (Fin p)).forget K).toLinearMap.comp
    ((equiv A c hc hs K).symm.toLinearMap.comp
      (TestFunction.ofSupportedInCLM ℂ hS).toLinearMap)).codRestrict _ (by
    intro η x hx
    exact reconstruct_supported A c hc hs (TestFunction.ofSupportedIn hS η) x
      (fun h ↦ hx (image_mono η.tsupport_subset h)))

omit [T2Space M] in
theorem fromSupported_scalar (S : Compacts E) (hS : (S : Set E) ⊆ c.target)
    (η : SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) S)
    (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x) :
    scalarEvaluation A x v (fromSupportedLM A c hc hs K S hS η).val=
      η (c x) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x (v i)) := by
  change scalarForm A (ofOpenForm c hc A hs
    (toOpenTest (targetOpen c) (TestFunction.ofSupportedIn hS η))) x v=_
  rw [scalarForm_ofOpenForm]
  rfl

omit [T2Space M] in
theorem fromSupported_continuous (S : Compacts E) (hS : (S : Set E) ⊆ c.target) :
    Continuous (fromSupportedLM (p := p) A c hc hs K S hS) := by
  let : CompleteSpace (SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) S) :=
    SmoothVectorSupported.completeSpace S
  let : FirstCountableTopology (SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) S) :=
    SmoothVectorSupported.firstCountable S
  apply supported_continuous_fromFrechet A _ (fromSupportedLM A c hc hs K S hS)
  intro x v
  have h : Continuous (fun η : SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) S ↦
      η (c x) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x (v i))) :=
    (continuous_eval_const (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x (v i))).comp
      (continuous_eval_const (c x))
  exact h.congr (fun η ↦ (fromSupported_scalar A c hc hs K S hS η x v).symm)

def fromSupportedCLM (S : Compacts E) (hS : (S : Set E) ⊆ c.target) :
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ℂ) S →L[ℂ]
      (A.formCover (Fin p)).supported (c.symm '' (S : Set E)) :=
  ⟨fromSupportedLM A c hc hs K S hS,fromSupported_continuous A c hc hs K S hS⟩

omit [T2Space M] in
theorem fromTest_continuous : Continuous ((equiv (p := p) A c hc hs K).symm) := by
  apply (TestFunction.continuous_iff_continuous_comp (equiv (p := p) A c hc hs K).symm.toLinearMap).mpr
  intro S hS
  have hcompact := S.isCompact.image_of_continuousOn (c.continuousOn_symm.mono hS)
  obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hcompact
  exact (((A.formCover (Fin p)).stageInclusion K n).continuous.comp
    (((A.formCover (Fin p)).supportInclusion hn).continuous.comp
      (fromSupportedCLM A c hc hs K S hS).continuous)).congr (fun η ↦ by
        apply Subtype.ext
        rfl)

def continuousEquiv : ManifoldCompactDeRham.Space A K p ≃L[ℂ]
    CompactDeRham.Space (F := ℂ) (targetOpen c) p where
  toLinearEquiv := equiv A c hc hs K
  continuous_toFun := toTest_continuous A c hc hs K
  continuous_invFun := fromTest_continuous A c hc hs K

theorem continuousEquiv_d (f : ManifoldCompactDeRham.Space A K p) :
    continuousEquiv A c hc hs K (ManifoldCompactDeRham.d A K p f)=
      CompactDeRham.d (targetOpen c) p (continuousEquiv A c hc hs K f) :=
  equiv_d A c hc hs K f

end ANNS.ChartCompactForms
