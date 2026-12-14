module

public import ANNS.ChapterI.AdaptedFormCurrents
public import ANNS.ChapterI.BundleKernelCoverChanges

/-! # Cover independence of genuine manifold form currents

The cover is changed by the canonical LF isomorphism preserving the section.
The comparison uses the intrinsic form integral and actual chart Jacobians.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.AdaptedCenters

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A D : AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local instance instAdaptedFormCoverChangesLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCoverChangesLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCoverChangesLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCoverChangesLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
  [DecidableEq κ] in
theorem dualFormCoordinate_continuous (f : (A.formCover κ).compatible) (j : A.Index) :
    ContinuousOn (A.coefficientCover.dualFormCoordinate ((A.formCover κ).glue f) j) (A.chart j).target := by
  have h := (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ).symm.continuous.comp_continuousOn
    ((A.formCover κ).coordinateValue_smooth f j).continuousOn
  apply h.congr
  intro y hy
  dsimp only [Function.comp_def]
  rw [A.formCover_coordinateValue κ f j hy]
  exact ((DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ).symm_apply_apply _).symm

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)
    (α : CoordinateCover.FormSection (E := E) (B := B) ι)
    (hαA : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate α j) (A.chart j).target μ)
    (hαD : ∀ j,LocallyIntegrableOn (D.coefficientCover.formCoordinate α j) (D.chart j).target μ)
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (P : OrientedAtlasIntegral.OrientedCover D.chart)

theorem formCurrent_change_cover (K L : CompactExhaustion M) (f : (A.formCover κ).TestSpace K)
    (hpos : ∀ j k y,y ∈ ((A.chart j).symm.trans (D.chart k)).source →
      0 < (fderiv ℝ ((A.chart j).symm.trans (D.chart k)) y).det) :
    A.formCurrent b α μ hαA O K f=
      D.formCurrent b α μ hαD P L ((A.formCover κ).testSpaceChangeCover (D.formCover κ) K L f) := by
  let S := (A.formCover κ).sectionCarrier f
  have hf := (A.formCover κ).sectionCarrier_supported f
  have hg : ((A.formCover κ).testSpaceChangeCover (D.formCover κ) K L f).val ∈
      (D.formCover κ).supported S :=
    ((A.formCover κ).changeCover_mem_supported (D.formCover κ) S f.val).mpr hf
  rw [A.formCurrent_apply b α μ hαA O K f S hf,D.formCurrent_apply b α μ hαD P L _ S hg]
  change _=D.coefficientCover.formIntegral b α
    ((D.formCover κ).glue ((A.formCover κ).changeCover (D.formCover κ) f.val)) μ P S
  rw [(A.formCover κ).changeCover_preserves_section (D.formCover κ) f.val]
  apply A.coefficientCover.formIntegral_change_cover b α _ μ O D.coefficientCover P S
    hαA (A.dualFormCoordinate_continuous f.val) hαD _ hf hpos
  have h := D.dualFormCoordinate_continuous ((A.formCover κ).changeCover (D.formCover κ) f.val)
  rw [(A.formCover κ).changeCover_preserves_section (D.formCover κ) f.val] at h
  exact h

end ANNS.SmoothBundle.AdaptedCenters
