module

public import ANNS.ChapterI.SobolevFredholm
public import ANNS.ChapterI.EllipticAdjointCriterion
public import ANNS.ChapterI.EllipticNormTransport

/-! # ANNS I.8.32 and I.8.35 — changing the ambient Hilbert inner product

Includes the chart W⁰ norm and every equivalent L² Hilbert realization.
The equivalence is only topological and is never used as an isometry.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.EllipticEstimate

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ}

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

def hilbertDomainMap (m : ℕ) : C.SobolevSpace P (0+m) →L[ℂ] H :=
  e.toContinuousLinearMap.comp (C.sobolevToL2 P (0+m))

theorem hilbertDomainMap_compact (hm : 0 < m) :
    IsCompactOperator (C.hilbertDomainMap P e m) :=
  (C.sobolevToL2_compact P (Nat.lt_add_of_pos_right hm)).clm_comp e.toContinuousLinearMap

theorem hilbertDomainMap_injective (m : ℕ) : Injective (C.hilbertDomainMap P e m) :=
  e.injective.comp (C.sobolevToL2_injective P _)

theorem hilbertDomainMap_dense (m : ℕ) : DenseRange (C.hilbertDomainMap P e m) :=
  e.surjective.denseRange.comp (C.sobolevToL2_dense P _) e.continuous

theorem hilbertDomainMap_smooth (m : ℕ) (f : C.compatible) :
    C.hilbertDomainMap P e m (C.sobolevInclusion P (0+m) f) = e (C.sobolevInclusion P 0 f) := by
  change e (C.sobolevToL2 P _ _) = _
  rw [sobolevToL2_inclusion]

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (Q : C.DifferentialOperator m)

def hilbertDifferential : C.SobolevSpace P (0+m) →L[ℂ] H :=
  e.toContinuousLinearMap.comp (C.differentialSobolev P Q 0)

theorem hilbertDifferential_smooth (f : C.compatible) :
    C.hilbertDifferential P e Q (C.sobolevInclusion P (0+m) f) =
      e (C.sobolevInclusion P 0 (Q.map f)) := by
  change e (C.differentialSobolev P Q 0 _) = _
  rw [differentialSobolev_inclusion]

def hilbertRealization : Operator.Map H H :=
  EllipticEstimate.realization (C.hilbertDomainMap P e m) (C.hilbertDifferential P e Q)

theorem hilbertEstimate (he : C.SmoothEstimateAt P Q 0) :
    ∃ A : ℝ, 0 < A ∧ Estimate (C.hilbertDomainMap P e m) (C.hilbertDifferential P e Q) A := by
  obtain ⟨c,hc,h⟩ := he
  refine EllipticEstimate.transport (ContinuousLinearEquiv.refl ℂ _) e.symm _ _ _ _
    ?_ ?_ hc (C.differentialEstimate_extend P Q 0 h)
  · intro v
    exact e.symm_apply_apply _
  · intro v
    exact e.symm_apply_apply _

end ANNS.SmoothBundle.CoordinateCover
