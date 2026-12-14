module

public import ANNS.ChapterI.BundlePrimalForms
public import ANNS.ChapterI.BundleDualConnection

/-! # The actual global primal connection on bundle-valued tangent forms

The input is the ordinary primal connection atlas. The local covariant
derivatives obey its frame and tangent transformations, hence reconstruct
one global section. No operator overlap law is assumed separately.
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

namespace ANNS.BundleConnection.Primal
open ConnectionForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}


abbrev Section (p : ℕ) := SmoothBundle.CoordinateCover.FormSection (E := E) (B := B) (Fin p)

abbrev coordinate (η : Section (E := E) (B := B) p) := A.coefficientCover.formCoordinate η

abbrev fromCoordinate (j : A.Index) (a : E → Form E (Fin r → ℂ) p) :=
  A.coefficientCover.fromFormCoordinate j a

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_fromCoordinate (j : A.Index) (a : E → Form E (Fin r → ℂ) p)
    {y : E} (hy : y ∈ (A.chart j).target) : coordinate A (fromCoordinate A j a) j y=a y :=
  A.coefficientCover.formCoordinate_fromFormCoordinate j a hy

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_injective_at (α β : Section (E := E) (B := B) p)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source)
    (h : coordinate A α j (A.chart j x)=coordinate A β j (A.chart j x)) : α x=β x :=
  A.coefficientCover.formCoordinate_injective_at α β j hx h

variable (Γ : PrimalAtlas A)

def localD (η : Section (E := E) (B := B) p) (j : A.Index) :
    E → Form E (Fin r → ℂ) (p+1) :=
  covariantExterior E (Fin r → ℂ) p (Γ.matrix j) (coordinate A η j)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localD_smooth (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target) (j : A.Index) :
    ContDiffOn ℝ ∞ (localD A Γ η j) (A.chart j).target :=
  covariantExterior_smooth _ _ p (A.chart j).open_target _ _ (Γ.smooth j) (hη j)

theorem localD_transition (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target)
    (j k : A.Index) {y : E} (hy : y ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source) :
    localD A Γ η j y=
      coefficientAction E (Fin r → ℂ) (p+1)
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
  have hηk := ((hη k).differentiableOn (by simp)).differentiableAt
    ((A.chart k).open_target.mem_nhds ((A.chart k).map_source hy.2))
  unfold localD
  rw [covariantExterior_eventuallyEq E _ p (Γ.matrix j) heq]
  exact covariantExterior_changeCoordinates p e g (Γ.matrix j) (Γ.matrix k)
    (coordinate A η k) hg hηk hf (Γ.gauge j k y hy)

theorem localD_reconstruction_eq (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target)
    (j k : A.Index) {x : M} (hj : x ∈ (A.chart j).source) (hk : x ∈ (A.chart k).source) :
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
  exact localD_transition A Γ η hη j k hy

def sectionD (η : Section (E := E) (B := B) p) : Section (E := E) (B := B) (p+1) := fun x ↦
  fromCoordinate A (A.modelCover.covers x).choose (localD A Γ η (A.modelCover.covers x).choose) x

theorem sectionD_eq_local (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source) :
    sectionD A Γ η x=fromCoordinate A j (localD A Γ η j) x :=
  localD_reconstruction_eq A Γ η hη _ j (A.modelCover.covers x).choose_spec hx

theorem coordinate_sectionD (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A (sectionD A Γ η) j y=localD A Γ η j y := by
  have H := coordinate_fromCoordinate A j (localD A Γ η j) hy
  unfold coordinate SmoothBundle.CoordinateCover.formCoordinate at H ⊢
  rw [sectionD_eq_local A Γ η hη j ((A.chart j).map_target hy)]
  exact H

theorem sectionD_coordinate_smooth (η : Section (E := E) (B := B) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate A η j) (A.chart j).target)
    (j : A.Index) : ContDiffOn ℝ ∞ (coordinate A (sectionD A Γ η) j) (A.chart j).target :=
  (localD_smooth A Γ η hη j).congr (fun _ hy ↦ coordinate_sectionD A Γ η hη j hy)


end ANNS.BundleConnection.Primal
