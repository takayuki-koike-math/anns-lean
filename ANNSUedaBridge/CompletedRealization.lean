module

public import ANNSUedaBridge.JetLiftCycle
public import ANNSUedaBridge.CompletionKernel

/-! # ANNS IV.2.28. The existence and uniqueness assertion of (283) for H¹. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology
open Oka.Grauert
open scoped Center.Layer

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

include hr hc in
theorem coefficient_surjectivity (x : ∀ n,(jets C n).HOne)
    (h : ∀ n,transition C (Nat.le_succ n) (x (n+1)) = x n) :
    ∃ u : (completed C).HOne,∀ n,coefficient C n u = x n := by
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  choose T _ hp hs using fun p : C => Center.atlas A hc p ⊤ trivial
  have ht : iSup T = ⊤ := top_unique fun p _ => Opens.mem_iSup.mpr ⟨p,hp p⟩
  obtain ⟨a,ha,he⟩ := tower hr hc hs ht x h
  let c : Cycle (completed C) T := {
    total := ht
    val i j p hi hj n := (a n).val i j p hi hj
    regular i j := ⟨fun n => (a n).regular i j,
      fun p m n l => he m n l i j p.val p.property.1 p.property.2⟩
    add i j k p hi hj hk := funext fun n => (a n).add i j k p hi hj hk }
  exact ⟨c.cohomology,fun n => (c.induce (a n) (atOrder n) (regular_atOrder n)
    (fun _ _ _ _ _ => rfl)).trans (ha n)⟩

include hr hc in
theorem unique_class (x : ∀ n,(jets C n).HOne)
    (h : ∀ n,transition C (Nat.le_succ n) (x (n+1)) = x n) :
    ∃! u : (completed C).HOne,∀ n,coefficient C n u = x n := by
  obtain ⟨u,hu⟩ := coefficient_surjectivity hr hc x h
  exact ⟨u,hu,fun _ e => coefficient_injective hr hc
    (funext fun n => (e n).trans (hu n).symm)⟩

end JetSystem
end
end ANNS.ChapterIV.JetTopology
