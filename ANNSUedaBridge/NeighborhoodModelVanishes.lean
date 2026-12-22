module

public import ANNSUedaBridge.NeighborhoodModelAction
public import ANNS.ChapterIII.TwoQuotients

/-! # ANNS IV.1.1–6. Factoring over a closed space and its reduction -/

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

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

theorem vanishes_iff (I : DefiningIdeal R) (a : T ⟶ R) :
    I.Vanishes a ↔ ∀ p, (extendIdeal a I).atPoint p = ⊥ := by
  rw [DefiningIdeal.vanishes_stalk]
  apply forall_congr'
  intro p
  rw [extended_stalk,Ideal.map_eq_bot_iff_le_ker]

theorem Below.kills {I J : DefiningIdeal R} (h : Below I J) {a : T ⟶ R}
    (e : J.Vanishes a) : I.Vanishes a := by
  rw [DefiningIdeal.vanishes_stalk] at e ⊢
  exact fun p => (h _).trans (e p)

theorem Respects.kills {I : DefiningIdeal R} {J : DefiningIdeal S}
    {a : T ⟶ R} {f : T ⟶ S} (h : Respects I J a f) (e : I.Vanishes a) : J.Vanishes f := by
  rw [vanishes_iff] at e ⊢
  exact fun p => bot_unique ((h p).trans (e p).le)

theorem ideal_below_radical (A : ANM) : Below A.I A.radical := by
  intro p
  rw [radical_at]
  exact Ideal.le_radical

theorem kills_radical_iff (A : ANM) (a : T ⟶ A.X) (h : Reduced T) :
    A.radical.Vanishes a ↔ A.I.Vanishes a := by
  refine ⟨(ideal_below_radical A).kills,?_⟩
  rw [DefiningIdeal.vanishes_stalk,DefiningIdeal.vanishes_stalk]
  intro e p z hz
  rw [radical_at] at hz
  obtain ⟨n,hn⟩ := hz
  have t := RingHom.mem_ker.mp (e p hn)
  rw [map_pow] at t
  let := h p
  exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n,t⟩)

theorem center_centered (A : ANM) : A.Centered A.radical.inclusionMap := by
  intro p
  rw [← A.radical_support]
  exact p.property

theorem center_kills (A : ANM) : A.I.Vanishes A.radical.inclusionMap :=
  A.ideal_below_radical.kills (IteratedQuotient.vanishes_self _)

end ANM
end
end ANNS.ChapterIV