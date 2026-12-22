module

public import ANNSUedaBridge.StrictCokernel
public import ANNSUedaBridge.SteinLimit

/-! # ANNS IV.1.41. The LF cokernel and compatibility with every representative. -/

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

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

open scoped QuotientGroup

open scoped Sequence

variable [T2Space X]

theorem vertices_frechet : S.vertices.FrechetStages :=
  ⟨fun n => inferInstanceAs (T2Space (S.panels n).Vertices),
   fun n => inferInstanceAs (FirstCountableTopology (S.panels n).Vertices),
   fun n => Sequence.complete_natural (F:=(S.panels n).Vertices)⟩

theorem cocycles_frechet : S.cocycles.FrechetStages :=
  ⟨fun n => inferInstanceAs (T2Space (S.panels n).cycles),
   fun n => inferInstanceAs (FirstCountableTopology (S.panels n).cycles),
   fun n => Sequence.complete_natural (F:=↥(S.panels n).cycles)⟩

/-- IV.1.41. The actual strict LF presentation for O in degree 1. -/
def lfIso (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    let _ := Families.natural C
    S.differential.Cokernel ≃L[ℂ] (convergent C).HOne := by
  let _ := Families.natural C
  exact S.differential.cokernelIso.trans (S.formula_278 hr hc)

theorem lfIso_apply (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (i : ℕ) (x : (S.panels i).cycles) :
    let _ := Families.natural C
    S.lfIso hr hc (S.differential.node i x) = (S.panels i).toGerm x := by
  let _ := Families.natural C
  change S.formula_278 hr hc (S.differential.cokernelIso (S.differential.node i x)) = _
  rw [Differential.cokernelIso_apply,S.formula_278_apply]

theorem proposition_1_41 (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    let _ := Families.natural C
    (S.cocycles.paired S.vertices).Strict ∧ S.cocycles.Strict ∧
    ∃ e : (S.cocycles.SumSpace ⧸ S.differential.relation.toLinearMap.range) ≃L[ℂ]
        (convergent C).HOne,∀ i (x : (S.panels i).cycles),
        e (S.differential.node i x) = (S.panels i).toGerm x := by
  let _ := Families.natural C
  obtain ⟨h,k,_⟩ := S.differential.proposition_1_28 S.cocycles_frechet S.vertices_frechet
  exact ⟨h,k,S.lfIso hr hc,S.lfIso_apply hr hc⟩

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
