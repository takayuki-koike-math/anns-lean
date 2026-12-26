module

public import ANNSUedaBridge.CenterAdjunctionWhole

/-! # ANNS IV.1.14. The precise vanishing condition on the source -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

open RedCpxSp
variable {X Y Z : RedCpxSp} {A B C : ANM} {R S T : LocRingSpC}

theorem zero_vanishes (u : T ⟶ R) : (DefiningIdeal.zero R).Vanishes u := by
  rw [DefiningIdeal.vanishes_stalk]
  intro p
  rw [DefiningIdeal.zero_atPoint]
  exact bot_le

theorem zero_pulls (J : DefiningIdeal R) (u : T ⟶ R) :
    (DefiningIdeal.zero T).Pulls J u ↔ J.Vanishes u := by
  rw [DefiningIdeal.pulls_germs,DefiningIdeal.vanishes_stalk]
  apply forall_congr'
  intro p
  rw [DefiningIdeal.zero_atPoint]
  exact forall_congr' fun z => imp_congr_right fun _ => Ideal.mem_bot.trans RingHom.mem_ker.symm

theorem evaluate_vanishes (f : whole X ⟶ A) : A.I.Vanishes (evaluate f) :=
  (act_respects f (whole_id_centered X)).kills (zero_vanishes (𝟙 X.X))

theorem evaluate_radical (f : whole X ⟶ A) : A.radical.Vanishes (evaluate f) :=
  (A.kills_radical_iff _ X.reduced).mpr (evaluate_vanishes f)

def fromWhole (u : X.X ⟶ A.X) (e : A.I.Vanishes u) : whole X ⟶ A :=
  (globalRep (A:=whole X) (B:=A) ((zero_pulls A.I u).mpr e)).arrow

theorem evaluate_fromWhole (u : X.X ⟶ A.X) (e : A.I.Vanishes u) :
    evaluate (fromWhole u e) = u := by
  rw [evaluate,fromWhole,act_global,Category.id_comp]

theorem fromWhole_evaluate (f : whole X ⟶ A) :
    fromWhole (evaluate f) (evaluate_vanishes f) = f :=
  evaluate_injective X A (evaluate_fromWhole _ _)

theorem inclusion_kills (u : X.X ⟶ A.center) :
    A.I.Vanishes (u ≫ A.radical.inclusionMap) :=
  A.ideal_below_radical.kills
    ((A.radical.universal _).mpr ⟨u,rfl,fun _ e => (cancel_mono _).mp e⟩)

end ANM
end
end ANNS.ChapterIV