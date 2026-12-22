module

public import ANNS.ChapterIII.KazamaCohomologyOne
public import ANNS.ChapterIII.KazamaEulerFunction

/-! # ANNS III.2.203. The logarithmic vertical derivative gives a nonzero sheaf obstruction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

def seamOperator : Space starPlane →ₗ[ℂ] O A hu (intersection A hu starPlane) :=
  (overlapIso A hu circular_star).symm.toLinearMap.comp (seamOnly A).toLinearMap

theorem seam_read (f : Space starPlane) :
    overlaps A hu circular_star (seamOperator A hu f) = seamOnly A f :=
  (overlapIso A hu circular_star).apply_symm_apply _

theorem seam_connect (f : Space starPlane) :
    connecting A hu starPlane (seamOperator A hu f) =
      representOne A hu circular_star (seamOnly A f) := rfl

theorem seam_zero_iff (f : Space starPlane) :
    connecting A hu starPlane (seamOperator A hu f) = 0 ↔
      f ∈ (operator (circular_star hu)).range := by
  rw [seam_connect,← LinearMap.mem_ker,← exactOne]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨bandMean A.mpos A.second g.2,?_⟩
    exact (average_differential A (circular_star hu) g).symm.trans
      ((congrArg (differenceMean A) hg).trans (average_seam A f))
  rintro ⟨g,rfl⟩
  exact ⟨diagonal A g,differential_diagonal A (circular_star hu) g⟩

theorem seam_outside (k : Nonresonant u) (d : ¬ Bound u) :
    ∃ f : Space starPlane,
      connecting A hu starPlane (seamOperator A hu (Euler.weighted f)) ≠ 0 := by
  obtain ⟨f,hf⟩ := Euler.out_of_range (circular_star hu) hu k d
  exact ⟨f,fun h => hf ((seam_zero_iff A hu _).mp h)⟩

theorem bound_of_vertical_boundary (k : Nonresonant u)
    (h : ∀ f : Space starPlane, seamOperator A hu (Euler.weighted f) ∈
      LinearMap.range (boundary A hu starPlane)) : Bound u := by
  by_contra d
  obtain ⟨f,hf⟩ := seam_outside A hu k d
  have t := h f
  rw [connecting_kernel,LinearMap.mem_ker] at t
  exact hf t

end ANNS.ChapterIII.Kazama.Suspension
