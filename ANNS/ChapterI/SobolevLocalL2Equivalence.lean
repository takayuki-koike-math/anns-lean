module

public import ANNS.ChapterI.LocalL2SmoothDensity
public import ANNS.ChapterI.LocalL2SobolevNorm
public import ANNS.ChapterI.SobolevWeakJets

/-! # The order-zero Sobolev completion is the actual locally L² section space

This proves the unnumbered identification after ANNS I.8.23. The target is
the pre-existing quotient of measurable bundle sections by chartwise a.e.
equality. Its completeness and smooth density have been proved separately.
Every higher Sobolev space now embeds into that actual section quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem smoothLocalL2Inclusion_norm (f : C.compatible) :
    ‖C.smoothLocalL2Inclusion P volume f‖=‖C.sobolevInclusion P 0 f‖ :=
  C.localL2Norm_smooth P f

def sobolevZeroToLocalL2 : C.SobolevSpace P 0 →ₗᵢ[ℂ] C.LocalL2Space volume P :=
  (C.smoothLocalL2Inclusion P volume).extendOfIsometry (C.sobolevInclusion_dense P 0)
    (C.smoothLocalL2Inclusion_norm P)

theorem sobolevZeroToLocalL2_inclusion (f : C.compatible) :
    C.sobolevZeroToLocalL2 P (C.sobolevInclusion P 0 f)=C.smoothLocalL2Inclusion P volume f :=
  LinearMap.extendOfIsometry_eq _ _ _ f

theorem sobolevZeroToLocalL2_dense : DenseRange (C.sobolevZeroToLocalL2 P) :=
  (C.smoothLocalL2Inclusion_dense P volume).mono (by
    rintro _ ⟨f,rfl⟩
    exact ⟨C.sobolevInclusion P 0 f,C.sobolevZeroToLocalL2_inclusion P f⟩)

theorem sobolevZeroToLocalL2_surjective : Surjective (C.sobolevZeroToLocalL2 P) := by
  have hc := (C.sobolevZeroToLocalL2 P).isometry.isClosedEmbedding.isClosed_range
  have hr : range (C.sobolevZeroToLocalL2 P)=univ :=
    hc.closure_eq.symm.trans (C.sobolevZeroToLocalL2_dense P).closure_eq
  exact range_eq_univ.mp hr

def sobolevLocalL2Equiv : C.SobolevSpace P 0 ≃ₗᵢ[ℂ] C.LocalL2Space volume P :=
  LinearIsometryEquiv.ofSurjective (C.sobolevZeroToLocalL2 P) (C.sobolevZeroToLocalL2_surjective P)

theorem sobolevLocalL2Equiv_inclusion (f : C.compatible) :
    C.sobolevLocalL2Equiv P (C.sobolevInclusion P 0 f)=C.smoothLocalL2Inclusion P volume f :=
  C.sobolevZeroToLocalL2_inclusion P f

theorem sobolevLocalL2Equiv_symm_smooth (f : C.compatible) :
    (C.sobolevLocalL2Equiv P).symm (C.smoothLocalL2Inclusion P volume f)=C.sobolevInclusion P 0 f := by
  rw [← C.sobolevLocalL2Equiv_inclusion P f,LinearIsometryEquiv.symm_apply_apply]

def sobolevToLocalL2 (k : ℕ) : C.SobolevSpace P k →L[ℂ] C.LocalL2Space volume P :=
  (C.sobolevLocalL2Equiv P).toContinuousLinearEquiv.toContinuousLinearMap.comp (C.sobolevToL2 P k)

theorem sobolevToLocalL2_injective (k : ℕ) : Injective (C.sobolevToLocalL2 P k) :=
  (C.sobolevLocalL2Equiv P).injective.comp (C.sobolevToL2_injective P k)

theorem sobolevToLocalL2_dense (k : ℕ) : DenseRange (C.sobolevToLocalL2 P k) :=
  (C.sobolevLocalL2Equiv P).surjective.denseRange.comp (C.sobolevToL2_dense P k)
    (C.sobolevLocalL2Equiv P).continuous

theorem sobolevToLocalL2_norm_le (k : ℕ) (f : C.SobolevSpace P k) :
    ‖C.sobolevToLocalL2 P k f‖ ≤ ‖f‖ := by
  change ‖C.sobolevLocalL2Equiv P (C.sobolevToL2 P k f)‖ ≤ ‖f‖
  rw [(C.sobolevLocalL2Equiv P).norm_map]
  exact C.sobolevToL2_norm_le P k f

theorem sobolevToLocalL2_inclusion (k : ℕ) (f : C.compatible) :
    C.sobolevToLocalL2 P k (C.sobolevInclusion P k f)=C.smoothLocalL2Inclusion P volume f := by
  change C.sobolevLocalL2Equiv P (C.sobolevToL2 P k (C.sobolevInclusion P k f))=_
  rw [C.sobolevToL2_inclusion P k,C.sobolevLocalL2Equiv_inclusion P]

theorem sobolevToLocalL2_lower {k l : ℕ} (hkl : k ≤ l) (f : C.SobolevSpace P l) :
    C.sobolevToLocalL2 P k (C.sobolevLower P hkl f)=C.sobolevToLocalL2 P l f := by
  refine (C.sobolevInclusion_dense P l).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  rw [C.sobolevLower_inclusion P hkl,C.sobolevToLocalL2_inclusion P k,C.sobolevToLocalL2_inclusion P l]

end ANNS.SmoothBundle.CoordinateCover
