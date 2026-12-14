module

public import ANNS.ChapterI.BundleDualTransition

/-! # Reconstructing genuine smooth bundle-valued forms from local forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

local instance instBundleFormReconstructionModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFormReconstructionModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFormReconstructionModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFormReconstructionFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

abbrev Forms (p : ℕ) := (A.formCover (Fin p)).compatible

abbrev Section (p : ℕ) := SmoothBundle.CoordinateCover.DualFormSection (E := E) (B := B) (Fin p)

def coordinate (η : Section (E := E) (B := B) p) (j : A.Index) (y : E) :
    ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) p :=
  A.coefficientCover.dualFormCoordinate η j y

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_eq_model (f : Forms A p) (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A ((A.formCover (Fin p)).glue f) j y=
      (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm
        ((A.formCover (Fin p)).coordinateValue f j y) := by
  rw [A.formCover_coordinateValue (Fin p) f j hy,ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_smooth (f : Forms A p) (j : A.Index) :
    ContDiffOn ℝ ∞ (coordinate A ((A.formCover (Fin p)).glue f) j) (A.chart j).target :=
  (((DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    ((A.formCover (Fin p)).coordinateValue_smooth f j)).congr (fun _ hy ↦ coordinate_eq_model A f j hy)

def fromCoordinate (j : A.Index) (a : E → ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) p)
    (x : M) : DualFormBundle.Fiber (E := E) B (Fin p) x :=
  ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
    (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p) (a (A.chart j x)))

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_fromCoordinate (j : A.Index)
    (a : E → ConnectionForms.Form E ((Fin r → ℂ) →L[ℂ] ℂ) p)
    {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A (fromCoordinate A j a) j y=a y := by
  apply (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).injective
  unfold coordinate
  rw [← A.formCover_coordinate (Fin p) (fromCoordinate A j a) j hy]
  change ((A.formCover (Fin p)).trivialization j).linearMapAt ℂ ((A.chart j).symm y)
    (((A.formCover (Fin p)).trivialization j).symmₗ ℂ ((A.chart j).symm y)
      (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p) (a (A.chart j ((A.chart j).symm y)))))=_
  rw [((A.formCover (Fin p)).trivialization j).linearMapAt_symmₗ
    ((A.formCover (Fin p)).source_subset j ((A.chart j).map_target hy)),(A.chart j).right_inv hy]

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem fromCoordinate_coordinate (η : Section (E := E) (B := B) p)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source) :
    fromCoordinate A j (coordinate A η j) x=η x := by
  have H := A.formCover_coordinate (Fin p) η j ((A.chart j).map_source hx)
  rw [(A.chart j).left_inv hx] at H
  unfold fromCoordinate coordinate
  rw [← H,((A.formCover (Fin p)).trivialization j).symmₗ_linearMapAt
    ((A.formCover (Fin p)).source_subset j hx)]

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_injective_at (η θ : Section (E := E) (B := B) p)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source)
    (h : coordinate A η j (A.chart j x)=coordinate A θ j (A.chart j x)) : η x=θ x := by
  rw [← fromCoordinate_coordinate A η j hx,← fromCoordinate_coordinate A θ j hx]
  exact congrArg (fun z ↦ ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
    (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p) z)) h

def smoothSection (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target) :
    ContMDiffSection 𝓘(ℝ,E) (Fin (DualFormBundle.rank (E := E) (Fin r → ℂ) (Fin p)) → ℂ) ∞
      (DualFormBundle.Fiber (E := E) B (Fin p)) := by
  refine ⟨η,?_⟩
  intro x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  let : MemTrivializationAtlas ((A.formCover (Fin p)).trivialization j) :=
    (A.formCover (Fin p)).trivialization_mem j
  apply (((A.formCover (Fin p)).trivialization j).contMDiffAt_section_iff
    ((A.formCover (Fin p)).source_subset j hj)).mpr
  have hs := ((DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin p)).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn (hη j)
  have hc := hs.contMDiffOn.comp
    (contMDiffOn_of_mem_maximalAtlas (A.modelCover.chart_smooth j)) (A.chart j).mapsTo
  apply (hc.contMDiffAt ((A.chart j).open_source.mem_nhds hj)).congr_of_eventuallyEq
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with z hz
  change (((A.formCover (Fin p)).trivialization j) ⟨z,η z⟩).2=_
  rw [← congrFun (((A.formCover (Fin p)).trivialization j).coe_linearMapAt_of_mem (R := ℂ)
    ((A.formCover (Fin p)).source_subset j hz)) (η z)]
  have H := A.formCover_coordinate (Fin p) η j ((A.chart j).map_source hz)
  rw [(A.chart j).left_inv hz] at H
  exact H

def ofSection (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target) : Forms A p :=
  (A.formCover (Fin p)).sectionFamily (smoothSection A η hη)

theorem glue_ofSection (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target) :
    (A.formCover (Fin p)).glue (ofSection A η hη)=η :=
  congrArg (fun s : ContMDiffSection 𝓘(ℝ,E)
    (Fin (DualFormBundle.rank (E := E) (Fin r → ℂ) (Fin p)) → ℂ) ∞
      (DualFormBundle.Fiber (E := E) B (Fin p)) ↦ (s : ∀ x,DualFormBundle.Fiber (E := E) B (Fin p) x))
    ((A.formCover (Fin p)).glue_sectionFamily (smoothSection A η hη))

end ANNS.BundleConnection
