module

public import ANNSUedaBridge.SteinDifferential

/-! # ANNS IV.1.41. Realization on the shrinking system without any separatedness assumption. -/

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
include hr hc in
theorem test {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] (f : (convergent C).HOne →ₗ[ℂ] F)
    (h : ∀ n,Continuous (f.comp (S.panels n).toGerm)) :
    let _ := Families.natural C
    Continuous f := by
  change @Continuous _ _ (Families.natural C) _ f
  rw [← S.topology hr hc]
  exact (Families.continuous_iff S.panels f).mpr h

def realization (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    let _ := Families.natural C
    S.differential.Realization (convergent C).HOne := by
  let _ := Families.natural C
  refine {
    q := fun i => (S.panels i).toGerm
    compat := fun _ _ l => S.res_class l
    onto := Families.generates_of_stein S.panels hc S.steinCofinal
    exact_iff := fun _ => S.zero_iff_boundary hr hc
    continuous := fun i => Families.continuous_map (id : Panels C → Panels C) (S.panels i)
    final := fun f h => S.test hr hc f h }

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
