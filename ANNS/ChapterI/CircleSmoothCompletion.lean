module

public import ANNS.ChapterI.CircleSmoothFunctions
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! # The smooth periodic completion is the Fourier Sobolev space

The norm on the smooth space is the actual derivative-integral norm divided
by `sqrt (2*pi)`, as proved by Parseval. The completion map is surjective
because finite trigonometric sums are dense. The ANNS normalization is
recorded separately and is not treated as an equality of different norms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology MeasureTheory
open scoped ContDiff Classical

namespace ANNS.CircleSobolev

abbrev SmoothPeriodicPreHilbert (k : ℕ) := LinearMap.range (smoothFourierLM k)

def smoothPeriodicSection (k : ℕ) : smoothCircle →ₗ[ℂ] SmoothPeriodicPreHilbert k :=
  (smoothFourierLM k).rangeRestrict

theorem smoothPeriodicSection_bijective (k : ℕ) : Bijective (smoothPeriodicSection k) := by
  refine ⟨fun f g h ↦ smoothFourierLM_injective k (congrArg Subtype.val h),?_⟩
  rintro ⟨u,⟨f,rfl⟩⟩
  exact ⟨f,rfl⟩

abbrev SmoothPeriodicCompletion (k : ℕ) := UniformSpace.Completion (SmoothPeriodicPreHilbert k)

def smoothPeriodicInclusion (k : ℕ) : smoothCircle →ₗ[ℂ] SmoothPeriodicCompletion k :=
  (UniformSpace.Completion.toComplₗᵢ : SmoothPeriodicPreHilbert k →ₗᵢ[ℂ]
    SmoothPeriodicCompletion k).toLinearMap.comp (smoothPeriodicSection k)

theorem smoothPeriodicInclusion_dense (k : ℕ) : DenseRange (smoothPeriodicInclusion k) := by
  have h : range (smoothPeriodicInclusion k)=
      range ((↑) : SmoothPeriodicPreHilbert k → SmoothPeriodicCompletion k) := by
    change range (((↑) : SmoothPeriodicPreHilbert k → SmoothPeriodicCompletion k) ∘
      smoothPeriodicSection k)=_
    rw [range_comp,(smoothPeriodicSection_bijective k).2.range_eq,image_univ]
  change Dense (range (smoothPeriodicInclusion k))
  rw [h]
  exact UniformSpace.Completion.denseRange_coe

def periodicCompletionToFourier (k : ℕ) : SmoothPeriodicCompletion k →ₗᵢ[ℂ] Space k :=
  (LinearMap.range (smoothFourierLM k)).subtype.extendOfIsometry
    (UniformSpace.Completion.denseRange_coe (α := SmoothPeriodicPreHilbert k))
    (fun f ↦ ((UniformSpace.Completion.toComplₗᵢ : SmoothPeriodicPreHilbert k →ₗᵢ[ℂ]
      SmoothPeriodicCompletion k).norm_map f).symm)

theorem periodicCompletionToFourier_inclusion (k : ℕ) (f : smoothCircle) :
    periodicCompletionToFourier k (smoothPeriodicInclusion k f)=smoothFourierLM k f :=
  LinearMap.extendOfIsometry_eq _ _ _ (smoothPeriodicSection k f)

theorem periodicCompletionToFourier_dense (k : ℕ) : DenseRange (periodicCompletionToFourier k) :=
  (smoothFourierLM_dense k).mono (by
    rintro _ ⟨f,rfl⟩
    exact ⟨smoothPeriodicInclusion k f,periodicCompletionToFourier_inclusion k f⟩)

theorem periodicCompletionToFourier_surjective (k : ℕ) : Surjective (periodicCompletionToFourier k) := by
  have hc := (periodicCompletionToFourier k).isometry.isClosedEmbedding.isClosed_range
  exact range_eq_univ.mp (hc.closure_eq.symm.trans (periodicCompletionToFourier_dense k).closure_eq)

def periodicCompletionEquiv (k : ℕ) : SmoothPeriodicCompletion k ≃ₗᵢ[ℂ] Space k :=
  LinearIsometryEquiv.ofSurjective (periodicCompletionToFourier k) (periodicCompletionToFourier_surjective k)

theorem periodicCompletionEquiv_inclusion (k : ℕ) (f : smoothCircle) :
    periodicCompletionEquiv k (smoothPeriodicInclusion k f)=smoothFourierLM k f :=
  periodicCompletionToFourier_inclusion k f

theorem smoothPeriodicInclusion_norm_sq (k : ℕ) (f : smoothCircle) :
    ‖smoothPeriodicInclusion k f‖^2=(2*Real.pi)⁻¹*
      ∑ m ∈ Finset.range (k+1),∫ x in 0..2*Real.pi,
        ‖iteratedDeriv m (fun y : ℝ ↦ f.val (y : AddCircle (2*Real.pi))) x‖^2 := by
  rw [← (periodicCompletionEquiv k).norm_map,periodicCompletionEquiv_inclusion]
  change ‖smoothPeriodicToSpace k _ (smoothCircle_contDiff f) (smoothCircle_periodic f)‖^2=_
  rw [smoothPeriodicToSpace_norm_sq,Finset.mul_sum]

def periodicLower {k l : ℕ} (hkl : k ≤ l) :
    SmoothPeriodicCompletion l →L[ℂ] SmoothPeriodicCompletion k :=
  (periodicCompletionEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lower hkl).comp (periodicCompletionEquiv l).toContinuousLinearEquiv.toContinuousLinearMap)

theorem periodicLower_inclusion {k l : ℕ} (hkl : k ≤ l) (f : smoothCircle) :
    periodicLower hkl (smoothPeriodicInclusion l f)=smoothPeriodicInclusion k f := by
  apply (periodicCompletionEquiv k).injective
  change periodicCompletionEquiv k ((periodicCompletionEquiv k).symm
    (lower hkl (periodicCompletionEquiv l (smoothPeriodicInclusion l f))))=_
  rw [LinearIsometryEquiv.apply_symm_apply,periodicCompletionEquiv_inclusion,periodicCompletionEquiv_inclusion]
  apply coefficient_injective k
  funext n
  rw [lower_coefficient,smoothFourierLM_coefficient,smoothFourierLM_coefficient]

theorem periodicLower_compact {k l : ℕ} (hkl : k < l) : IsCompactOperator (periodicLower hkl.le) :=
  ((lower_compact hkl).comp_clm (periodicCompletionEquiv l).toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (periodicCompletionEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap

end ANNS.CircleSobolev
