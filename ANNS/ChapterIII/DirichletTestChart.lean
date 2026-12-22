module

public import ANNS.ChapterIII.DirichletDistribution

/-! # ANNS III.2.176. The test space of a complex line in a finite product. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

open ComplexTangent TopologicalSpace Bidegree LocalDolbeault Plurisubharmonic.Representation
open OneOne Wirtinger Hypersurface
variable {n : ℕ} {Ω : Opens (H n)} {h₁ h₂ : H n → ℂ}

abbrev lineOpen (U : Set ℂ) (ho : IsOpen U) : Opens (H 1) :=
  ⟨plane ⁻¹' U,ho.preimage plane.continuous⟩

theorem plane_measure : MeasurePreserving ⇑plane volume volume :=
  volume_preserving_funUnique (Fin 1) ℂ

theorem inv_measure : MeasurePreserving ⇑plane.symm volume volume :=
  (volume_preserving_funUnique (Fin 1) ℂ).symm _

theorem plane_test (ho : IsOpen U) (φ : Test (lineOpen U ho)) :
    ContDiff ℝ ∞ (φ ∘ plane.symm) ∧ HasCompactSupport (φ ∘ plane.symm) ∧
      tsupport (φ ∘ plane.symm) ⊆ U := by
  have hs : tsupport (φ ∘ plane.symm) ⊆ plane '' tsupport ⇑φ := by
    apply closure_minimal _ (φ.hasCompactSupport.image plane.continuous).isClosed
    intro z hz
    exact ⟨_,subset_closure (show φ (plane.symm z) ≠ 0 from hz),plane.apply_symm_apply z⟩
  exact ⟨φ.contDiff.comp (plane.symm.contDiff.restrict_scalars ℝ),
    (φ.hasCompactSupport.image plane.continuous).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (image_subset_iff.mpr φ.tsupport_subset)⟩

theorem plane_integral (ho : IsOpen U) (φ : Test (lineOpen U ho)) (f : ℂ → ℂ) (a : ℂ) :
    ∫ y, f (plane y) * fderiv ℝ φ y (plane.symm a) =
    ∫ z, f z * fderiv ℝ (φ ∘ plane.symm) z a := by
  rw [← inv_measure.integral_comp plane.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  rw [plane.apply_symm_apply,
    fderiv_comp z (φ.contDiff.differentiable (by simp) _) (plane.symm.differentiableAt.restrictScalars ℝ)]
  have he : fderiv ℝ plane.symm z = plane.symm.toContinuousLinearMap.restrictScalars ℝ :=
    ((plane.symm.toContinuousLinearMap.hasFDerivAt).restrictScalars ℝ).fderiv
  rw [he]
  rfl

theorem plane_eq (i : Fin 1) : plane.symm 1 = e i := by
  funext j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  simp [e,plane_symm]

end Planar

end ANNS.ChapterIII.Uniformization
