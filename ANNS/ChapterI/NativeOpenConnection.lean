module

public import ANNS.ChapterI.NativeOpenPrimalForms

/-! # The actual connection on an open submanifold

The already constructed global section operator is local. Its coordinate
formula is proved under smoothness on the open domain only; no global
extension or new connection compatibility is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open
open ConnectionForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) (Γ : PrimalAtlas A) {p : ℕ}

theorem localD_transition_on (U : Opens M) (η : Section (E := E) (B := B) p)
    (hη : SmoothOn A U η) (j k : A.Index) {y : E}
    (hy : y ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source)
    (hU : (A.chart j).symm y ∈ U) :
    localD A Γ η j y=coefficientAction E (Fin r → ℂ) (p+1)
      (A.coefficientCover.frameChange A.coefficientCover j k y)
      ((localD A Γ η k (A.coefficientCover.mixedTransition A.coefficientCover j k y)).compContinuousLinearMap
        (fderiv ℝ (A.coefficientCover.mixedTransition A.coefficientCover j k) y)) := by
  let e := A.coefficientCover.mixedTransition A.coefficientCover j k
  let g := A.coefficientCover.frameChange A.coefficientCover j k
  have heq : coordinate A η j =ᶠ[𝓝 y] (fun z ↦ coefficientAction E (Fin r → ℂ) p
      (g z) ((coordinate A η k (e z)).compContinuousLinearMap (fderiv ℝ e z))) := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    exact A.coefficientCover.formCoordinate_transition A.coefficientCover η j k hz
  have hg := ((A.coefficientCover.frameChange_smooth A.coefficientCover j k).differentiableOn
    (by simp)).differentiableAt (e.open_source.mem_nhds hy)
  have hf := (SmoothChartLocalLp.transition_smooth (A.chart j) (A.chart k)
    (A.modelCover.chart_smooth j) (A.modelCover.chart_smooth k)).contDiffAt (e.open_source.mem_nhds hy)
  have hk : e y ∈ domain A U k := by
    refine ⟨(A.chart k).map_source hy.2,?_⟩
    change (A.chart k).symm (A.coefficientCover.mixedTransition A.coefficientCover j k y) ∈ U
    rw [A.coefficientCover.mixedTransition_inverse A.coefficientCover j k hy]
    exact hU
  have hηk := ((hη k).differentiableOn (by simp)).differentiableAt
    ((domain A U k).isOpen.mem_nhds hk)
  unfold localD
  rw [covariantExterior_eventuallyEq E _ p (Γ.matrix j) heq]
  exact covariantExterior_changeCoordinates p e g (Γ.matrix j) (Γ.matrix k)
    (coordinate A η k) hg hηk hf (Γ.gauge j k y hy)

theorem localD_reconstruction_eq_on (U : Opens M) (η : Section (E := E) (B := B) p)
    (hη : SmoothOn A U η) (j k : A.Index) {x : M} (hU : x ∈ U)
    (hj : x ∈ (A.chart j).source) (hk : x ∈ (A.chart k).source) :
    fromCoordinate A j (localD A Γ η j) x=fromCoordinate A k (localD A Γ η k) x := by
  have hy : A.chart j x ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source :=
    ⟨(A.chart j).map_source hj,by
      change (A.chart j).symm (A.chart j x) ∈ (A.chart k).source
      rw [(A.chart j).left_inv hj]
      exact hk⟩
  apply coordinate_injective_at A _ _ j hj
  rw [coordinate_fromCoordinate A j _ ((A.chart j).map_source hj)]
  have H := A.coefficientCover.formCoordinate_transition A.coefficientCover
    (fromCoordinate A k (localD A Γ η k)) j k hy
  change coordinate A (fromCoordinate A k (localD A Γ η k)) j (A.chart j x)=_ at H
  rw [H]
  change localD A Γ η j (A.chart j x)=coefficientAction E _ (p+1) _
    ((coordinate A (fromCoordinate A k (localD A Γ η k)) k
      (A.coefficientCover.mixedTransition A.coefficientCover j k (A.chart j x))).compContinuousLinearMap _)
  have ht : A.coefficientCover.mixedTransition A.coefficientCover j k (A.chart j x) ∈
      (A.chart k).target := (A.chart k).map_source hy.2
  rw [coordinate_fromCoordinate A k (localD A Γ η k) ht]
  apply localD_transition_on A Γ U η hη j k hy
  rwa [(A.chart j).left_inv hj]

theorem sectionD_eq_local_on (U : Opens M) (η : Section (E := E) (B := B) p)
    (hη : SmoothOn A U η) (j : A.Index) {x : M} (hU : x ∈ U)
    (hx : x ∈ (A.chart j).source) :
    sectionD A Γ η x=fromCoordinate A j (localD A Γ η j) x :=
  localD_reconstruction_eq_on A Γ U η hη _ j hU (A.modelCover.covers x).choose_spec hx

theorem coordinate_sectionD_on (U : Opens M) (η : Section (E := E) (B := B) p)
    (hη : SmoothOn A U η) (j : A.Index) {y : E} (hy : y ∈ domain A U j) :
    coordinate A (sectionD A Γ η) j y=localD A Γ η j y := by
  have H := coordinate_fromCoordinate A j (localD A Γ η j) hy.1
  unfold coordinate SmoothBundle.CoordinateCover.formCoordinate at H ⊢
  rw [sectionD_eq_local_on A Γ U η hη j hy.2 ((A.chart j).map_target hy.1)]
  exact H

theorem sectionD_smoothOn (U : Opens M) (η : Section (E := E) (B := B) p)
    (hη : SmoothOn A U η) : SmoothOn A U (sectionD A Γ η) := by
  intro j
  have H := covariantExterior_smooth E (Fin r → ℂ) p (domain A U j).isOpen
    (Γ.matrix j) (coordinate A η j) ((Γ.smooth j).mono (fun _ h ↦ h.1)) (hη j)
  exact H.congr (fun y hy ↦ coordinate_sectionD_on A Γ U η hη j hy)

def smoothD (U : Opens M) (α : Space A U p) : Space A U (p+1) :=
  pack A U (sectionD A Γ α.val) (sectionD_smoothOn A Γ U α.val α.property.1)

theorem smoothD_coordinate (U : Opens M) (α : Space A U p)
    (j : A.Index) {y : E} (hy : y ∈ domain A U j) :
    coordinate A (smoothD A Γ U α).val j y=localD A Γ α.val j y := by
  rw [coordinate_congr_at A (smoothD A Γ U α).val (sectionD A Γ α.val) j y
    (pack_apply A U _ _ hy.2)]
  exact coordinate_sectionD_on A Γ U α.val α.property.1 j hy

end ANNS.BundleConnection.Primal.Open
