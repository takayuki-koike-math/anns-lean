module

public import ANNSUedaBridge.ClosedSteinValues
public import ANNSUedaBridge.ClosedSteinSequence

/-! # ANNS IV.2.17. Reading a transition on germs of a common representative -/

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

open Tower

theorem vertical_values (d : m ≤ n) (z : sectionAt R n B) :
    recut (Intrinsic.ideal R) d ((Intrinsic.ideal R).pre B)
        (values (Intrinsic.ideal R) n B z) =
      values (Intrinsic.ideal R) m B ((vertical R d).val.app (op B) z) := by
  let I := Intrinsic.ideal R
  apply Subtype.ext
  funext p
  obtain ⟨A,i,a,w,k⟩ := Oka.Transfer.epi_lifts (project (layer R n)) inferInstance
    B z p.val.val p.property
  have e : (project (layer R n)).val.app (op A) w = Coherence.cut (layers R n) i z := k
  have f : (project (layer R m)).val.app (op A) w =
      Coherence.cut (layers R m) i ((vertical R d).val.app (op B) z) := by
    rw [← natural,← e]
    exact (apply_comp _ _ _ (vertical_eq R d) A w).symm
  let q : I.pre A := ⟨p.val,a⟩
  have l := values_cut I n i z q
  have t := values_cut I m i ((vertical R d).val.app (op B) z) q
  change lower (I.atPoint p.val.val) d ((values I n B z).val p) =
    (values I m B ((vertical R d).val.app (op B) z)).val p
  rw [← l,← t,← e,← f]
  change lower _ d ((values I n A ((project (thick I n)).val.app (op A) w)).val q) =
    (values I m A ((project (thick I m)).val.app (op A) w)).val q
  rw [values_project,values_project]
  rfl


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
