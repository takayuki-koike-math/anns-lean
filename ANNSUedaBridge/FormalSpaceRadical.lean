module

public import ANNSUedaBridge.FormalSpaceCocone
public import ANNSUedaBridge.FormalSpaceIntrinsic

/-! # ANNS IV.2.18. Intrinsic vanishing is the radical of every finite reduction kernel -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

set_option maxHeartbeats 217000

theorem intrinsic_projection (n : ℕ) (p : J.base) (a : Stalk J p) :
    (projectMap J n).val.stalkMap (centerPoint J n p) a ∈
      (Intrinsic.ideal (thick J n).object).atPoint (centerPoint J n p) ↔
    a ∈ vanishingIdeal J p :=
  Intrinsic.vanish_homeo (projectMap J n) (projectMap_inducing J n)
    (projectMap_cover J n) (centerPoint J n p) a

theorem intrinsic_radical (h : IsComplexSpace R) (hj : J.IsCoherent)
    (p : J.base) (n : ℕ) :
    vanishingIdeal J p = (RingHom.ker (reduction J p n)).radical :=
  (Intrinsic.intrinsic_ker (projectMap J n) (projectMap_inducing J n) (projectMap_cover J n)
    (jet_complex h hj n) (centerPoint J n p)).trans
      (congrArg Ideal.radical (projectMap_ker J n (centerPoint J n p)))

theorem at_intrinsic (h : IsComplexSpace R) (hj : J.IsCoherent)
    (p : J.base) (n : ℕ) :
    RingHom.ker (reduction J p n) ≤ vanishingIdeal J p :=
  Ideal.le_radical.trans (intrinsic_radical J h hj p n).ge

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
