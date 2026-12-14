module

public import ANNS.ChapterI.BoundaryDomainStokes
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # The boundary integrals are supported on the actual topological frontier

Boundary-adapted charts send the actual frontier to the coordinate hyperplane.
Consequently the assembled boundary integral depends only on the restriction
of the tangent form to the geometric boundary. This is proved directly from
the face integral, without invoking Stokes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BoundaryDomainCharts
open BoxFormStokes OrientedAtlasIntegral ManifoldExteriorDerivative

variable {n : ℕ} {M A : Type*} [TopologicalSpace M]
    {c : A → OpenPartialHomeomorph M (Model n)} {Ω : Set M}
    (R : BoundaryDomainCharts c Ω)

theorem isImage (j : A) : (c j).IsImage Ω (R.kind j).region := by
  intro x hx
  have h := R.mem_iff j ((c j) x) ((c j).map_source hx)
  rwa [(c j).left_inv hx] at h

theorem frontier_halfSpace (i : Fin (n+1)) :
    frontier (halfSpace i)={y : Model n | y i=0} := by
  change frontier ((Function.eval i : Model n → ℝ) ⁻¹' Ici 0)=_
  have ho : IsOpenMap (Function.eval i : Model n → ℝ) := isOpenMap_eval i
  have hc : Continuous (Function.eval i : Model n → ℝ) := continuous_apply i
  have H := ho.preimage_frontier_eq_frontier_preimage hc (Ici (0 : ℝ))
  rw [frontier_Ici] at H
  exact H.symm

theorem boundary_point {j : A} {i : Fin (n+1)} (hj : R.kind j=.boundary i)
    {y : Fin n → ℝ} (hy : i.insertNth 0 y ∈ (c j).target) :
    (c j).symm (i.insertNth 0 y) ∈ frontier Ω := by
  apply ((R.isImage j).frontier.symm_apply_mem_iff hy).mpr
  rw [hj,DomainChartKind.region,frontier_halfSpace]
  exact Fin.insertNth_apply_same _ _ _

variable [ChartedSpace (Model n) M]

theorem chartBoundary_congr_on_frontier (j : A)
    (η θ : Section (E := Model n) (M := M) n)
    (h : ∀ x ∈ frontier Ω,η x=θ x) : R.chartBoundary j η=R.chartBoundary j θ := by
  cases hj : R.kind j with
  | outside => simp [chartBoundary,hj,DomainChartKind.boundaryIntegral]
  | inside => simp [chartBoundary,hj,DomainChartKind.boundaryIntegral]
  | boundary i =>
      simp only [chartBoundary,hj,DomainChartKind.boundaryIntegral]
      congr 1
      apply setIntegral_congr_fun
        ((c j).open_target.measurableSet.preimage (faceMap_smooth n i 0).continuous.measurable)
      intro y hy
      dsimp only
      unfold coordinate
      rw [h _ (R.boundary_point hj hy)]

theorem chartBoundary_zero (j : A) : R.chartBoundary j (0 : Section (E := Model n) (M := M) n)=0 := by
  have hz : coordinate (c j) (0 : Section (E := Model n) (M := M) n)=0 := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  unfold chartBoundary
  rw [hz]
  cases R.kind j <;> simp [DomainChartKind.boundaryIntegral]

theorem boundarySum_congr_on_frontier {K : Set M}
    (P : CompactSmoothPartition (E := Model n) (fun i ↦ (c i).source) K)
    (η θ : Section (E := Model n) (M := M) n)
    (h : ∀ x ∈ frontier Ω,η x=θ x) : R.boundarySum P η=R.boundarySum P θ := by
  apply Finset.sum_congr rfl
  intro j _
  apply R.chartBoundary_congr_on_frontier
  intro x hx
  exact congrArg (fun z ↦ P.weight j x • z) (h x hx)

theorem boundarySum_zero {K : Set M}
    (P : CompactSmoothPartition (E := Model n) (fun i ↦ (c i).source) K) :
    R.boundarySum P (0 : Section (E := Model n) (M := M) n)=0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hz : weightedSection (P.weight j) (0 : Section (E := Model n) (M := M) n)=0 := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change (P.weight j x : ℝ) • (0 : ℂ)=0
    exact smul_zero _
  rw [hz,chartBoundary_zero]

variable [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (C : OrientedCover c)

theorem boundaryIntegral_congr_on_frontier (K : Compacts M)
    (η θ : Section (E := Model n) (M := M) n)
    (h : ∀ x ∈ frontier Ω,η x=θ x) : R.boundaryIntegral C K η=R.boundaryIntegral C K θ :=
  R.boundarySum_congr_on_frontier (compactPartition c C K) η θ h

theorem boundaryIntegral_vanishes (K : Compacts M)
    (η : Section (E := Model n) (M := M) n) (h : ∀ x ∈ frontier Ω,η x=0) :
    R.boundaryIntegral C K η=0 :=
  (R.boundaryIntegral_congr_on_frontier C K η 0 h).trans
    (R.boundarySum_zero (compactPartition c C K))

end ANNS.BoundaryDomainCharts
