module

public import ANNSUedaBridge.SteinRealization

/-! # ANNS IV.1.41. The quotient by the coboundary on the two inductive limits. -/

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

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

/-- IV.1.41, formula (278), for O in degree 1. The source is a quotient
of a Module.DirectLimit by the image of the coboundary on direct limits. -/
def formula_278 (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    let _ := Families.natural C
    S.differential.Quot ≃L[ℂ] (convergent C).HOne := by
  let _ := Families.natural C
  let _ := Families.convex (id : Panels C → Panels C)
  exact (S.realization hr hc).iso

include hr hc in
theorem formula_278_apply (n : ℕ) (v : (S.panels n).cycles) :
    let _ := Families.natural C
    S.formula_278 hr hc (S.differential.boundaries.mkQ (S.cocycles.leg n v)) =
      (S.panels n).toGerm v := by
  let _ := Families.natural C
  let _ := Families.convex (id : Panels C → Panels C)
  exact (S.realization hr hc).iso_apply n v

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
