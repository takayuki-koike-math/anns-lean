module

public import ANNS.ChapterI.LocalL2ReconstructionKernel

/-! # The actual local L² quotient is a closed complemented L² subspace

The finite matrix of compact coordinate kernels is a continuous projection.
Its fixed space is exactly the localization of all actual locally-L² classes.
In particular that range is closed; no completeness premise is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open CoordinateMeasureChange

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))
    (μ : Measure E) [μ.IsAddHaarMeasure]

def reconstructionProjection : C.LocalL2JetSpace μ P →L[ℂ] C.LocalL2JetSpace μ P :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun w : P.Index × Fin r ↦
      ∑ z : P.Index × Fin r,(C.reconstructionKernel P μ w.1 z.1 w.2 z.2).comp (PiLp.proj 2 _ z))

theorem reconstructionProjection_component (v : C.LocalL2JetSpace μ P) (i : P.Index) (a : Fin r) :
    C.reconstructionProjection P μ v (i,a)=
      ∑ z : P.Index × Fin r,C.reconstructionKernel P μ i z.1 a z.2 (v z) := by
  simp only [reconstructionProjection,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,PiLp.continuousLinearEquiv_symm_apply,ContinuousLinearMap.pi_apply,
    sum_apply,PiLp.proj_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localize_reconstructLocalFunctions (f : P.Index → Fin r → E → ℂ) (i : P.Index) (a : Fin r) :
    C.localizedL2Function P (C.reconstructLocalFunctions P f) i a=
      ∑ z : P.Index × Fin r,compactKernelFunction (C.mixedTransition C (P.chart i) (P.chart z.1))
        (C.overlapCarrier C P P i z.1) (C.overlapMatrix C P P i z.1 a z.2) (f z.1 z.2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← C.localize_weightedLocalLift P]
  funext y
  rw [Finset.sum_apply]
  by_cases hy : y ∈ (C.chart (P.chart i)).target
  · simp only [localizedL2Function,indicator_of_mem hy,localizedL2Raw,reconstructLocalFunctions,
      sectionCoordinate,Finset.sum_apply,map_sum,Finset.mul_sum]
  · simp only [localizedL2Function,indicator_of_notMem hy,Finset.sum_const_zero]

theorem reconstructionProjection_ae (v : C.LocalL2JetSpace μ P) (i : P.Index) (a : Fin r) :
    C.reconstructionProjection P μ v (i,a) =ᵐ[μ]
      C.localizedL2Function P (C.reconstructLocalFunctions P (fun j b ↦ (v (j,b) : E → ℂ))) i a := by
  rw [C.reconstructionProjection_component P μ v i a]
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun z : P.Index × Fin r ↦ C.reconstructionKernel P μ i z.1 a z.2 (v z))
  have hk := ae_all_iff.mpr (fun z : P.Index × Fin r ↦ C.reconstructionKernel_ae P μ i z.1 a z.2 (v z))
  filter_upwards [hsum,hk] with y hy hkernel
  rw [hy,C.localize_reconstructLocalFunctions P]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun z _ ↦ hkernel z)

theorem reconstructionProjection_eq (v : C.LocalL2JetSpace μ P) :
    C.reconstructionProjection P μ v=C.localL2JetLM μ P (C.reconstructLocalL2 P μ v) := by
  rw [reconstructLocalL2,C.localL2JetLM_classMap μ P]
  apply PiLp.ext
  rintro ⟨i,a⟩
  apply Lp.ext
  exact (C.reconstructionProjection_ae P μ v i a).trans
    (C.localizedL2RepLM_ae μ P (C.reconstructLocalL2Representative P μ v) i a).symm

def reconstructLocalL2LM : C.LocalL2JetSpace μ P →ₗ[ℂ] C.locallyLpClasses μ 2 where
  toFun := C.reconstructLocalL2 P μ
  map_add' v w := by
    apply C.localL2JetLM_injective μ P
    rw [map_add,← C.reconstructionProjection_eq P μ,← C.reconstructionProjection_eq P μ,
      ← C.reconstructionProjection_eq P μ,map_add]
  map_smul' c v := by
    simp only [RingHom.id_apply]
    apply C.localL2JetLM_injective μ P
    rw [map_smul,← C.reconstructionProjection_eq P μ,← C.reconstructionProjection_eq P μ,map_smul]

theorem reconstructionProjection_localize (s : C.locallyLpClasses μ 2) :
    C.reconstructionProjection P μ (C.localL2JetLM μ P s)=C.localL2JetLM μ P s := by
  rw [C.reconstructionProjection_eq P μ,C.reconstructLocalL2_localize P μ]

theorem reconstructionProjection_idempotent (v : C.LocalL2JetSpace μ P) :
    C.reconstructionProjection P μ (C.reconstructionProjection P μ v)=C.reconstructionProjection P μ v := by
  rw [C.reconstructionProjection_eq P μ v,C.reconstructionProjection_localize P μ]

theorem localL2Jet_range_eq_fixed :
    range (C.localL2JetLM μ P)={v | C.reconstructionProjection P μ v=v} := by
  ext v
  constructor
  · rintro ⟨s,rfl⟩
    exact C.reconstructionProjection_localize P μ s
  · intro hv
    exact ⟨C.reconstructLocalL2 P μ v,(C.reconstructionProjection_eq P μ v).symm.trans hv⟩

theorem localL2Jet_range_closed : IsClosed (range (C.localL2JetLM μ P)) := by
  rw [C.localL2Jet_range_eq_fixed P μ]
  exact isClosed_eq (C.reconstructionProjection P μ).continuous continuous_id

end ANNS.SmoothBundle.CoordinateCover
