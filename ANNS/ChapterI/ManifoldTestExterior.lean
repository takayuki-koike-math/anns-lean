module

public import ANNS.ChapterI.ManifoldExteriorContinuity
public import ANNS.ChapterI.DistributionExtension

/-! # Scalar exterior differentiation on manifold tests and their strong duals

Locality proves preservation of every closed support bound. The continuous
fixed-support maps induce the actual LF operator, whose signed transpose is
the current differential with ANNS's degree convention.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldTestExteriorModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldTestExteriorModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldTestExteriorModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldTestExteriorFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

theorem smoothD_supported {K : Set M} (hK : IsClosed K)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) (hf : f ∈ (A.formCover (Fin p)).supported K) :
    smoothD A f ∈ (A.formCover (Fin (p+1))).supported K := by
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hx' : (A.chart j).symm (A.chart j x) ∉ K := by rwa [(A.chart j).left_inv hj]
  have heq : coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f) =ᶠ[𝓝 (A.chart j x)]
      (fun _ ↦ (0 : E [⋀^Fin p]→L[ℝ] ℂ)) := by
    filter_upwards [((A.chart j).continuousAt_symm ((A.chart j).map_source hj)).eventually
      (hK.isOpen_compl.mem_nhds hx')] with y hy
    ext v
    change (ScalarLineForms.scalarFormEquiv _ _
      ((A.formCover (Fin p)).globalEvaluation ((A.chart j).symm y) f)) _=0
    rw [hf _ hy,map_zero]
    rfl
  have hd0 : extDeriv (coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f))
      (A.chart j x)=0 := by
    rw [heq.extDeriv_eq]
    change ExteriorDerivative.alternation E ℂ p (fderiv ℝ (fun _ : E ↦ (0 : E [⋀^Fin p]→L[ℝ] ℂ)) (A.chart j x))=0
    have H : fderiv ℝ (fun _ : E ↦ (0 : E [⋀^Fin p]→L[ℝ] ℂ)) (A.chart j x)=0 :=
      (hasFDerivAt_const (0 : E [⋀^Fin p]→L[ℝ] ℂ) (A.chart j x)).fderiv
    rw [H,map_zero]
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change ManifoldSimplexCurrents.scalarForm A (smoothD A f) x=0
  rw [smoothD_scalarForm,d_eq_inChart A _ (coordinate_smooth A f) j hj]
  ext v
  change extDeriv (coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm A f)) (A.chart j x) _=0
  rw [hd0]
  rfl

def supportedD (K : Set M) (hK : IsClosed K) :
    (A.formCover (Fin p)).supported K →L[ℂ] (A.formCover (Fin (p+1))).supported K :=
  ((smoothDCLM A).comp ((A.formCover (Fin p)).supported K).subtypeL).codRestrict
    ((A.formCover (Fin (p+1))).supported K) (fun f ↦ smoothD_supported A hK f.val f.property)

variable [T2Space M]

def testDLM (K : CompactExhaustion M) :
    (A.formCover (Fin p)).TestSpace K →ₗ[ℂ] (A.formCover (Fin (p+1))).TestSpace K where
  toFun f := ⟨smoothD A f.val,by
    obtain ⟨L,hL,hf⟩ := f.property
    exact ⟨L,hL,smoothD_supported A hL.isClosed f.val hf⟩⟩
  map_add' f g := Subtype.ext ((smoothDLM A).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((smoothDLM A).map_smul z f.val)

def testDCLM (K : CompactExhaustion M) :
    (A.formCover (Fin p)).TestSpace K →L[ℂ] (A.formCover (Fin (p+1))).TestSpace K where
  toLinearMap := testDLM A K
  cont := by
    apply ((A.formCover (Fin p)).testSpace_continuous_iff K (testDLM A K)).mpr
    intro n
    have h := ((A.formCover (Fin (p+1))).stageInclusion K n).continuous.comp
      (supportedD (p := p) A (K n) (K.isCompact n).isClosed).continuous
    convert h using 1
    funext f
    apply Subtype.ext
    rfl

theorem testDCLM_val (K : CompactExhaustion M) (f : (A.formCover (Fin p)).TestSpace K) :
    (testDCLM A K f).val=smoothDCLM A f.val := rfl

theorem testD_square (K : CompactExhaustion M) (f : (A.formCover (Fin p)).TestSpace K) :
    testDCLM A K (testDCLM A K f)=0 := Subtype.ext (smoothD_square A f.val)

def currentD (K : CompactExhaustion M) (q : ℕ) :
    StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K) →L[ℂ]
      StrongDual ℂ ((A.formCover (Fin p)).TestSpace K) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (testDCLM A K)

theorem currentD_apply (K : CompactExhaustion M) (q : ℕ)
    (T : StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K))
    (f : (A.formCover (Fin p)).TestSpace K) :
    currentD A K q T f=(-1 : ℂ)^(q+1)*T (testDCLM A K f) := rfl

theorem currentD_square (K : CompactExhaustion M) (q : ℕ)
    (T : StrongDual ℂ ((A.formCover (Fin (p+2))).TestSpace K)) :
    currentD A K (q+1) (currentD A K q T)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [currentD_apply,currentD_apply,testD_square,map_zero,mul_zero,mul_zero]
  rfl

end ANNS.ManifoldExteriorDerivative
