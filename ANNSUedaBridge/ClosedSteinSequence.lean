module

public import ANNSUedaBridge.ClosedSteinChoose

/-! # ANNS IV.2.17. Compatible lifts of all finite orders -/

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

set_option maxHeartbeats 220000

theorem lift_sequence (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    {r : ℕ} {s : Fin r → Ringed.Sections R.space B} (g : Generators J s)
    (hs : ∀ n, SteinAt h B n) (t : Full J B) :
    ∃ a : ∀ n, sectionAt R n B,
      (∀ n, (horizontal J n).val.app (op B) (a n) = component J n B t) ∧
      ∀ {m n} (d : m ≤ n), (vertical R d).val.app (op B) (a n) = a m :=
  choose_sections (layers R) B
    (fun n z => (horizontal J n).val.app (op B) z = component J n B t)
    (fun {_ _} d => vertical R d) (vertical_self R)
    (fun {_ _ _} d e => vertical_comp R d e)
    (horizontal_surjective h hj (hs 0) (component J 0 B t))
    (fun n z e => lift_step (B:=B) (m:=n) (n:=n+1) h hj g (Nat.le_succ n) (hs n)
      (hs (n+1)) t z e)


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
