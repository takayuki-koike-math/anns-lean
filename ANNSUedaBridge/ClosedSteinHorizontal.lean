module

public import ANNSUedaBridge.ClosedSteinVia

/-! # ANNS IV.2.17. Horizontal and vertical lifts by Cartan B -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

open FormalSpace.OpenTower
set_option maxHeartbeats 250000

theorem horizontal_surjective (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) (hs : SteinAt h B n) :
    Surjective ((horizontal J n).val.app (op B)) := by
  have l := lift_restriction (R:=Intrinsic.stage R n) (J:=onLayer J n)
    (B:=(layer R n).pre B) (h.finite n) hs (onLayer_coherent h hj n)
  exact via_surjective (B:=B)
    (again (layer R n).inclusionMap (onLayer J n).inclusionMap)
    (combined J n) (horizontal J n) (hfact J n)
    (again_surjective (layer R n) (onLayer J n) (B:=B) l)

theorem horizontal_kernel (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (s : sectionAt R n B) :
    (horizontal J n).val.app (op B) s = 0 ↔
      asRing (layer R n) B s ∈ (onLayer J n).onOpen ((layer R n).pre B) := by
  exact (via_zero (B:=B)
    (again (layer R n).inclusionMap (onLayer J n).inclusionMap)
    (combined J n) (horizontal J n) (hfact J n) s).trans
    (again_zero (layer R n) (onLayer J n) B s)

theorem vertical_surjective (h : Intrinsic.IsFormal R) (d : m ≤ n)
    (hs : SteinAt h B n) : Surjective ((vertical R d).val.app (op B)) := by
  have l := lift_thick (R:=Intrinsic.stage R n) (J:=Intrinsic.ideal (Intrinsic.stage R n))
    (B:=(layer R n).pre B) (h.finite n) hs (Intrinsic.coherent (h.finite n)) m
  exact via_surjective (B:=B)
    (again (layer R n).inclusionMap (inside R n m).inclusionMap)
    (internalIso R d) (vertical R d) (vertical_fact R d)
    (again_surjective (layer R n) (inside R n m) (B:=B) l)


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
