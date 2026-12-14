module

public import ANNS.ChapterI.BundleLocalizedTests
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Every fiber value is realized by a genuine compact smooth section

This is the section part of the bump argument in ANNS I.8.26. The section
is constructed from an actual coordinate chart and bundle trivialization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle Metric
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)

theorem exists_compact_section_value (x : M) (v : B x) :
    ∃ s : C.compactSections,C.glue s.val x=v := by
  obtain ⟨j,hj⟩ := C.covers x
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp
    ((C.chart j).open_target.mem_nhds ((C.chart j).map_source hj))
  let b : ContDiffBump (C.chart j x) := ⟨R/4,R/2,by positivity,by linarith⟩
  let v₀ := (C.trivialization j).linearMapAt ℂ x v
  let φ : E → Fin r → ℂ := fun y ↦ b y • v₀
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.smul contDiff_const
  have hs : HasCompactSupport φ := b.hasCompactSupport.smul_right
  have hU : tsupport φ ⊆ (C.chart j).target := by
    refine (tsupport_smul_subset_left _ _).trans ?_
    have hbK : tsupport b ⊆ closedBall (C.chart j x) b.rOut := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      rw [b.support_eq] at hy
      exact ball_subset_closedBall hy
    refine hbK.trans ?_
    exact (closedBall_subset_ball (by dsimp [b]; linarith)).trans hball
  refine ⟨C.localizedTest j φ hφ hs hU,?_⟩
  rw [C.glue_eq _ j hj]
  change (C.trivialization j).symmₗ ℂ x
    (C.coordinateValue (C.localizedTest j φ hφ hs hU).val j (C.chart j x))=v
  rw [C.localizedTest_coordinate j φ hφ hs hU ((C.chart j).map_source hj)]
  have hb : b (C.chart j x)=1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  simp only [φ,hb,one_smul,v₀]
  exact (C.trivialization j).symmₗ_linearMapAt (C.source_subset j hj) v

theorem evaluation_surjective (x : M) : Function.Surjective (fun s : C.compatible ↦ C.glue s x) := by
  intro v
  obtain ⟨s,hs⟩ := C.exists_compact_section_value x v
  exact ⟨s.val,hs⟩

end ANNS.SmoothBundle.CoordinateCover
