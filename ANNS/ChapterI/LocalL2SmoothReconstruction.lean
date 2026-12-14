module

public import ANNS.ChapterI.LocalL2HilbertSpace
public import ANNS.ChapterI.LocalL2SmoothComparison
public import ANNS.ChapterI.SmoothBundleSections

/-! # Smoothness of reconstructed local data

Arbitrary globally smooth coordinate functions, after multiplication by the
compact square weights, give actual smooth bundle sections. This identifies
the reconstruction of smooth L² data with the original smooth-section map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle MeasureTheory IsManifold
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

theorem weightedLocalLift_contMDiff (i : P.Index) (f : Fin r → E → ℂ)
    (hf : ∀ a,ContDiff ℝ ∞ (f a)) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,Fin r → ℂ)) ∞
      (fun x ↦ (⟨x,C.weightedLocalLift P i f x⟩ : TotalSpace (Fin r → ℂ) B)) := by
  intro x
  by_cases hx : x ∈ (C.chart (P.chart i)).source
  · apply ((C.trivialization (P.chart i)).contMDiffAt_section_iff (C.source_subset (P.chart i) hx)).mpr
    have hw : ContDiffOn ℝ ∞ (fun y ↦ P.weight i ((C.chart (P.chart i)).symm y))
        (C.chart (P.chart i)).target :=
      contMDiffOn_iff_contDiffOn.mp ((P.weight i).property.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth (P.chart i))))
    have hm : ContDiffOn ℝ ∞ (fun y a ↦ (P.weight i ((C.chart (P.chart i)).symm y) : ℂ)*f a y)
        (C.chart (P.chart i)).target := contDiffOn_pi.mpr
      (fun a ↦ (Complex.ofRealCLM.contDiff.comp_contDiffOn hw).mul (hf a).contDiffOn)
    have hc := hm.contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas (C.chart_smooth (P.chart i)))
      (C.chart (P.chart i)).mapsTo
    apply (hc.contMDiffAt ((C.chart (P.chart i)).open_source.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [(C.chart (P.chart i)).open_source.mem_nhds hx] with z hz
    change (C.trivialization (P.chart i) ⟨z,C.weightedLocalLift P i f z⟩).2=
      fun a ↦ (P.weight i ((C.chart (P.chart i)).symm (C.chart (P.chart i) z)) : ℂ)*f a (C.chart (P.chart i) z)
    have he := congrFun ((C.trivialization (P.chart i)).coe_linearMapAt_of_mem (R := ℂ)
      (C.source_subset (P.chart i) hz)) (C.weightedLocalLift P i f z)
    rw [← he,weightedLocalLift,map_smul,
      (C.trivialization (P.chart i)).linearMapAt_symmₗ (C.source_subset (P.chart i) hz),
      (C.chart (P.chart i)).left_inv hz]
    rfl
  · have hn : x ∉ tsupport (P.weight i) := fun h ↦ hx (P.subordinate i h)
    apply (contMDiff_zeroSection ℝ B).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (P.weight i)).isOpen_compl.mem_nhds hn] with z hz
    change (⟨z,C.weightedLocalLift P i f z⟩ : TotalSpace (Fin r → ℂ) B)=⟨z,0⟩
    rw [C.weightedLocalLift_zero P i f hz]

def weightedLocalSmoothSection (i : P.Index) (f : Fin r → E → ℂ) (hf : ∀ a,ContDiff ℝ ∞ (f a)) :
    ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B :=
  ⟨C.weightedLocalLift P i f,C.weightedLocalLift_contMDiff P i f hf⟩

def reconstructedSmoothFamily (f : P.Index → Fin r → E → ℂ) (hf : ∀ i a,ContDiff ℝ ∞ (f i a)) :
    C.compatible := ∑ i,C.sectionFamily (C.weightedLocalSmoothSection P i (f i) (hf i))

theorem glue_reconstructedSmoothFamily (f : P.Index → Fin r → E → ℂ)
    (hf : ∀ i a,ContDiff ℝ ∞ (f i a)) :
    C.glue (C.reconstructedSmoothFamily P f hf)=C.reconstructLocalFunctions P f := by
  funext x
  change C.globalEvaluation x (∑ i,C.sectionFamily (C.weightedLocalSmoothSection P i (f i) (hf i)))=
    (∑ i,C.weightedLocalLift P i (f i)) x
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B ↦ s x)
    (C.glue_sectionFamily (C.weightedLocalSmoothSection P i (f i) (hf i)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def smoothLocalL2Inclusion : C.compatible →ₗ[ℂ] C.LocalL2Space μ P :=
  (C.localL2SpaceEquiv μ P).symm.toLinearMap.comp (C.smoothLocalL2Class μ)

theorem reconstruct_smoothLocalData (v : C.LocalL2JetSpace μ P)
    (f : P.Index → Fin r → E → ℂ) (hf : ∀ i a,ContDiff ℝ ∞ (f i a))
    (hv : ∀ i a,(v (i,a) : E → ℂ) =ᵐ[μ] f i a) :
    C.reconstructLocalL2CLM μ P v=C.smoothLocalL2Inclusion P μ (C.reconstructedSmoothFamily P f hf) := by
  apply (C.localL2SpaceEquiv μ P).injective
  change C.reconstructLocalL2 P μ v=C.smoothLocalL2Class μ (C.reconstructedSmoothFamily P f hf)
  apply Subtype.ext
  apply (C.measurableClassMk_eq_iff μ _ _).mpr
  change C.AESectionEq μ
    (C.reconstructLocalFunctions P (fun i a ↦ (v (i,a) : E → ℂ)))
    (C.glue (C.reconstructedSmoothFamily P f hf))
  rw [C.glue_reconstructedSmoothFamily P f hf]
  exact C.reconstructLocalFunctions_congr_ae P μ hv

end ANNS.SmoothBundle.CoordinateCover
