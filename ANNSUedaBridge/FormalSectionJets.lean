module

public import ANNSUedaBridge.FormalJetFrame

/-! # ANNS IV.6.15, arbitrary dimension. Jet restriction of a genuine section -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

/-- A holomorphic frame written on the intersections of the original
trivializations with one fixed open neighborhood of the center. -/
structure Section (P : Transition L I) (Z : Set X) where
  V : Opens X
  contains : Z ⊆ V
  val : I → X → ℂ
  hol : ∀ i x,x ∈ V → x ∈ P.U i → L.Good (val i) x
  ne : ∀ i x,x ∈ V → x ∈ P.U i → val i x ≠ 0
  law : ∀ i j x,x ∈ V → x ∈ P.U i → x ∈ P.U j → P.g i j x * val j x = val i x

namespace Section
variable (s : Section P J.support)

def jet (n : ℕ) : Frame P J n where
  val i x hx hi := ((germ_unit (s.hol i _ (s.contains hx) hi)
    (s.ne i _ (s.contains hx) hi)).map (proj J n x)).unit
  lift i x hx hi := ⟨s.V ⊓ P.U i,s.val i,⟨s.contains hx,hi⟩,inf_le_right,
    fun y hy => s.hol i y hy.1 hy.2,fun _ _ _ => rfl⟩
  glues i j x hx hi hj := by
    change proj J n x (germ L x (P.g i j)) * proj J n x (germ L x (s.val j)) =
      proj J n x (germ L x (s.val i))
    have hv := s.contains hx
    have a := P.hol i j _ hi hj
    have b := s.hol j _ hv hj
    rw [← map_mul,← germ_mul a b]
    apply congrArg (proj J n x)
    apply germ_congr (good_mul a b)
    filter_upwards [s.V.isOpen.mem_nhds hv,(P.U i).isOpen.mem_nhds hi,
      (P.U j).isOpen.mem_nhds hj] with y h k l
    exact s.law i j y h k l

def complete : Completed P J where
  frame := s.jet
  compatible _ _ _ _ _ _ _ := rfl

end Section
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
