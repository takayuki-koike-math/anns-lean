module

public import ANNSUedaBridge.NeighborhoodModelOpen

/-! # ANNS IV.1.1–6. Image ideals on a common source and the ideal condition -/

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

/-- Inclusion of the two ideal sheaves is checked on all stalks. -/
def Below (J K : DefiningIdeal R) : Prop := ∀ p, J.atPoint p ≤ K.atPoint p

theorem Below.refl (J : DefiningIdeal R) : Below J J := fun _ => le_rfl

theorem Below.trans {I J K : DefiningIdeal R} (h : Below I J) (k : Below J K) :
    Below I K := fun p => (h p).trans (k p)

theorem Below.support {J K : DefiningIdeal R} (h : Below J K) :
    K.support ⊆ J.support := by
  intro p hp e
  apply hp
  exact top_unique (e ▸ h p)

theorem Below.extension {J K : DefiningIdeal R} (h : Below J K) (f : T ⟶ R) :
    Below (extendIdeal f J) (extendIdeal f K) := by
  intro p
  rw [extended_stalk,extended_stalk]
  exact Ideal.map_mono (h _)

theorem below_pulls (f : T ⟶ R) (J : DefiningIdeal R) (K : DefiningIdeal T) :
    Below (extendIdeal f J) K ↔ K.Pulls J f :=
  by
    rw [DefiningIdeal.pulls_germs]
    apply forall_congr'
    intro p
    rw [extended_stalk, Ideal.map_le_iff_le_comap]
    rfl

/-- Comparison of the image ideals of two maps with common source, as
in the pullback condition of Definition IV.1.3. -/
def Respects (J : DefiningIdeal R) (K : DefiningIdeal S) (a : T ⟶ R) (f : T ⟶ S) : Prop :=
  Below (extendIdeal f K) (extendIdeal a J)

variable {I : DefiningIdeal R} {J : DefiningIdeal S} {K : DefiningIdeal L}
    {a : T ⟶ R} {f : T ⟶ S} {g : T ⟶ L}

theorem Respects.trans (h : Respects I J a f) (k : Respects J K f g) :
    Respects I K a g := Below.trans k h

theorem Respects.pre (h : Respects I J a f) {P : LocRingSpC} (b : P ⟶ T) :
    Respects I J (b ≫ a) (b ≫ f) := by
  rw [Respects,Resolution.extend_comp,Resolution.extend_comp]
  exact Below.extension h b

theorem Respects.support (h : Respects I J a f) (p : T.space)
    (hp : a.val.base p ∈ I.support) : f.val.base p ∈ J.support := by
  have t := Below.support h
  rw [extend_support,extend_support] at t
  exact t hp

theorem Respects.germs :
    Respects I J a f ↔ ∀ p : T.space, ∀ z ∈ J.atPoint (f.val.base p),
      f.val.stalkMap p z ∈ (I.atPoint (a.val.base p)).map (a.val.stalkMap p).hom := by
  rw [Respects,below_pulls,DefiningIdeal.pulls_germs]
  exact forall_congr' fun p => by rw [extended_stalk]

end ANM
end
end ANNS.ChapterIV