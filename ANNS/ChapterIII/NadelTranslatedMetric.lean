module

public import ANNS.ChapterIII.NadelRecenter

/-! # ANNS III.2.134. Uniform boundedness and the unchanged Jacobian under translation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)


open Atlas Atlas.Pure Plurisubharmonic
open _root_.Metric
variable {d : OpenPartialHomeomorph X (H (n+1))}
    (hd : A.Admits ⟨n+1,d⟩) (hs : ∀ y,y ∈ d.source)
    {Ω : Opens (H (n+1))} {p : H (n+1)} {r R : ℝ} {w : H (n+1) → WithBot ℝ}

theorem bounded_chart (ht : c.e.target ⊆ ball p r) : BoundedChart c := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall p r).bddAbove_image
    (Strict.smooth_square (n := n+1)).continuous.continuousOn
  refine ⟨K,fun z hz ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  exact hK (mem_image_of_mem Strict.square
    (ball_subset_closedBall (ht (show space (Fin (n+1)) z ∈ c.e.target from hz))))

open Jacobian OneOne

theorem recenter_jacobian (x y : X) :
    hol (between (recenter hd hs x).e d) ((recenter hd hs x).e y) = 1 := by
  let a := recenter hd hs x
  have he : between a.e d =ᶠ[𝓝 (a.e y)] (fun z ↦ z + d x) := by
    filter_upwards [a.e.open_target.eventually_mem (a.e.map_source (recenter_source hd hs x y))] with z hz
    exact d.right_inv hz.2
  have hf : HasFDerivAt (fun z : H (n+1) ↦ z + d x) (ContinuousLinearMap.id ℂ _) (a.e y) :=
    (hasFDerivAt_id _).add_const _
  change hol (between a.e d) (a.e y) = 1
  rw [hol,he.fderiv_eq,hf.fderiv]
  exact LinearMap.toMatrix'_id

open HolBundle HolBundle.Presentation
variable {b : A.Pure (n+1)} (G : Fundamental.Metric b)

theorem recenter_base (x y : X) :
    baseEntries G (recenter hd hs x).e ((recenter hd hs x).e y) = baseEntries G d (d y) := by
  let a := recenter hd hs x
  have hs' := recenter_source hd hs x y
  have hd' : a.e.symm (a.e y) ∈ d.source := by rw [a.e.left_inv hs']; exact hs _
  have hz : a.e y ∈ (between a.e d).source := ⟨a.e.map_source hs',hd'⟩
  rw [baseEntries_eq,baseEntries_eq,b.matrix_change G.val a.admitted hd hz,
    NormalCoordinates.pullMetric,
    show NormalCoordinates.jacobian (between a.e d) (a.e y) = 1 from recenter_jacobian hd hs x y]
  have hw : between a.e d (a.e y) = d y := congrArg d (a.e.left_inv hs')
  simp [hw,pull]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
