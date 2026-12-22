module

public import ANNSUedaBridge.NeighborhoodTopology

/-! # ANNS IV.2.27. Continuous finite restrictions on the locally convex final topology. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

theorem continuous_matrix (n : ℕ) :
    let _ := topology P
    Continuous ((Panels.coordinates hr hc n).toLinearMap.comp (linearRestriction C n)) := by
  let _ := topology P
  exact (continuous_iff P _).mpr (fun i => (P i).continuous_coordinates hr hc n)

theorem closed_kernel (n : ℕ) :
    let _ := topology P
    IsClosed ((restriction C n).ker : Set (convergent C).HOne) := by
  let _ := topology P
  let e := Panels.coordinates hr hc n
  let F := e.toLinearMap.comp (linearRestriction C n)
  have hh : Continuous F := continuous_matrix P hr hc n
  have he : ((restriction C n).ker : Set (convergent C).HOne) = {x | F x = 0} := by
    ext x
    exact (map_eq_zero_iff e e.injective).symm
  rw [he]
  exact isClosed_eq hh continuous_const

/-- Continuity to the jet group with any complex TVS topology. -/
theorem proposition_2_27 (n : ℕ)
    [TopologicalSpace (jets C n).HOne] [IsTopologicalAddGroup (jets C n).HOne]
    [ContinuousSMul ℂ (jets C n).HOne] :
    let _ := topology P
    Continuous (restriction C n) := by
  let _ := topology P
  let e := Panels.coordinates hr hc n
  have hh := continuous_matrix P hr hc n
  have he : (fun x => e.symm (e (restriction C n x))) = restriction C n :=
    funext (fun _ => e.symm_apply_apply _)
  rw [← he]
  exact e.symm.toLinearMap.continuous_of_finiteDimensional.comp hh

theorem formula_285 :
    let _ := topology P
    closure ({0} : Set (convergent C).HOne) ⊆ (Kfor C : Set (convergent C).HOne) := by
  let _ := topology P
  exact in_Kfor (closed_kernel P hr hc)

end Families

end
end ANNS.ChapterIV.JetTopology
