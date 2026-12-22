module

public import ANNSUedaBridge.PicCohomologyMap

/-! # ANNS IV.6.9. A line bundle from closed transition data. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.Trace
open AnalyticGerm
namespace AnalyticPicard
attribute [local instance] has_ext
namespace Atlas
variable {J : Type} {U : J → Opens X}
    (a : OrderedCech.Comparison.A (ambient X).sheaf U 1)

def transition (i j : J) : (ambient X).group (U i ⊓ U j) :=
  edge (ambient X).sheaf.obj U a i j inf_le_left inf_le_right

theorem transition_add (ha : d (ambient X).sheaf U 1 a = 0) (i j k : J) (p : X)
    (hi : p ∈ U i) (hj : p ∈ U j) (hk : p ∈ U k) :
    (transition a i j).val ⟨p,hi,hj⟩ + (transition a j k).val ⟨p,hj,hk⟩ =
      (transition a i k).val ⟨p,hi,hk⟩ := by
    let W := U i ⊓ U j ⊓ U k
    have fi : W ≤ U i := inf_le_left.trans inf_le_left
    have fj : W ≤ U j := inf_le_left.trans inf_le_right
    have fk : W ≤ U k := inf_le_right
    have e := delta_one (ambient X).sheaf.obj U a i j k fi fj fk
    unfold d at ha
    rw [ha] at e
    have hz : (0 : OrderedCech.S (ambient X).sheaf.obj W) = _ := (map_zero _).symm.trans e
    have eq : edge (ambient X).sheaf.obj U a i j fi fj + edge (ambient X).sheaf.obj U a j k fj fk =
        edge (ambient X).sheaf.obj U a i k fi fk := sub_eq_zero.mp (by rw [hz]; abel)
    exact congrArg (fun f : (ambient X).group W => f.val ⟨p,⟨hi,hj⟩,hk⟩) eq

def realize (ha : d (ambient X).sheaf U 1 a = 0)
    (hu : C ⊆ (iSup U : Opens X)) : Atlas C where
  Index := J
  domain i := U i
  line := {
    isOpen i := (U i).isOpen
    g i j := AnalyticGerm.scalar (transition a i j)
    hol _ _ := scalar_hol _
    ne i j := scalar_ne (transition a i j)
    law := by
      intro i j k x h
      unfold AnalyticGerm.scalar
      rw [raw_at _ (show x ∈ U i ⊓ U j from h.1),
        raw_at _ (show x ∈ U j ⊓ U k from ⟨h.1.2,h.2⟩),
        raw_at _ (show x ∈ U i ⊓ U k from ⟨h.1.1,h.2⟩),← map_mul]
      exact congrArg (fun u : AnalyticGerm.Star x => AnalyticGerm.eval x u.toMul.val)
        (transition_add a ha i j k x h.1.1 h.1.2 h.2) }
  covers _ hx := mem_iUnion.mpr (Opens.mem_iSup.mp (hu hx))

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
