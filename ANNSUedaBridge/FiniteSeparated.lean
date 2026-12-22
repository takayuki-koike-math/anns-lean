module

public import ANNSUedaBridge.ExactGermKernel

/-! # ANNS IV.2.27. IV.1.42 and IV.2.30(i) in the locally convex final topology. -/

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

theorem corollary_1_42 (hs : FiniteDimensional ℂ (convergent C).HOne) :
    @T2Space (convergent C).HOne (topology P) := by
  let _ := topology P
  let e := (Module.finBasis ℂ (convergent C).HOne).equivFun
  have he : Continuous e.toLinearMap :=
    (continuous_iff P _).mpr (fun i => (P i).finite_coordinates hr hc e)
  exact T2Space.of_injective_continuous e.injective he

theorem infinite_of_nonhausdorff (h : ¬ @T2Space (convergent C).HOne (topology P)) :
    ¬ FiniteDimensional ℂ (convergent C).HOne :=
  fun a => h (corollary_1_42 P hr hc a)

open scoped QuotientGroup
open AnalyticPicard

theorem proposition_2_30_i (hs : FiniteDimensional ℂ (convergent C).HOne)
    [∀ n,TopologicalSpace (jets C n).HOne] [∀ n,IsTopologicalAddGroup (jets C n).HOne]
    [∀ n,ContinuousSMul ℂ (jets C n).HOne] [∀ n,T2Space (jets C n).HOne] :
    let _ := topology P
    let _ := group P
    let _ := convex P
    ∃ k,∀ n ≥ k, formalSubspace C = (linearRestriction C n).ker ∧
      ∃ e : ((convergent C).HOne ⧸ formalSubspace C) ≃L[ℂ] (linearRestriction C n).range,
        ∀ x : (convergent C).HOne, (e (Submodule.Quotient.mk x)).val = restriction C n x := by
  let _ := topology P
  let _ := group P
  let _ := convex P
  let _ := corollary_1_42 P hr hc hs
  obtain ⟨k,hk⟩ := stable_from hs
  exact ⟨k,fun n h => ⟨hk n h,stableQuotient hs (hk n h),stableQuotient_apply hs (hk n h)⟩⟩

end Families

end
end ANNS.ChapterIV.JetTopology
