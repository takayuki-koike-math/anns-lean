module

public import ANNSUedaBridge.ClosedSteinProjection

/-! # ANNS IV.2.17. The two restrictions commute -/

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

def horizontal (J : DefiningIdeal R) (n : ℕ) : layers R n ⟶ quotient J n :=
  again (layer R n).inclusionMap (onLayer J n).inclusionMap ≫
    (reorder J n).hom ≫ (levelIso J n).inv

theorem horizontal_eq (J : DefiningIdeal R) (n : ℕ) :
    project (layer R n) ≫ horizontal J n = project J ≫ reduce J n := by
  unfold horizontal project
  rw [← Category.assoc,again_comp,← Category.assoc,reorder_eq J n,
    ← again_comp J.inclusionMap (equations J n).inclusionMap,Category.assoc]
  exact congrArg (fun f => restrictScalars J.inclusionMap ≫ f) (level_inv J n)

def vertical (R : LocRingSpC) (d : m ≤ n) : layers R n ⟶ layers R m :=
  pass (JetStage.inclusion (Intrinsic.ideal R) d) (inclusion_over (Intrinsic.ideal R) d)

theorem vertical_eq (R : LocRingSpC) (d : m ≤ n) :
    project (layer R n) ≫ vertical R d = project (layer R m) :=
  pass_eq _ (inclusion_over (Intrinsic.ideal R) d)

theorem square (J : DefiningIdeal R) (d : m ≤ n) :
    vertical R d ≫ horizontal J m = horizontal J n ≫ down J d := by
  rw [← cancel_epi (project (layer R n)),← Category.assoc,vertical_eq,horizontal_eq,
    ← Category.assoc,horizontal_eq,Category.assoc,reduce_down]


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
