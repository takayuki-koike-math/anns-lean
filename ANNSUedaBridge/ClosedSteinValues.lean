module

public import ANNSUedaBridge.ClosedSteinChoose

/-! # ANNS IV.2.17. Germs on a common center at each finite order -/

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

/-- Use the common center for all orders. -/
def values (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (s : Coherence.Sec (closedModule (thick J n)) B) : JetStage.Sec J n (J.pre B) := by
  let z := (quotientSections J n ((thick J n).pre B)).symm s
  let f : J.base ⟶ (thick J n).base := sameCenter (R:=R) (thick_support J n).symm
  refine ⟨fun p => z.val ⟨f p.val,p.property⟩,?_⟩
  intro p
  obtain ⟨W,r,b,h⟩ := z.property ⟨f p.val,p.property⟩
  refine ⟨W,r,b,?_⟩
  filter_upwards [f.hom.continuous.continuousAt (x:=p.val) |>.eventually h] with y hy
  exact fun a c => hy a c

theorem values_project (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (s : Ringed.Sections R.space B) (p : J.pre B) :
    (values J n B ((project (thick J n)).val.app (op B) s)).val p =
      Tower.take (J.atPoint p.val.val) n (germAt R p.property s) := by
  change ((coincide J n (centerPoint J n p.val)).symm
    (coincide J n (centerPoint J n p.val)
      (Tower.take (J.atPoint p.val.val) n (germAt R p.property s)))) = _
  exact RingEquiv.symm_apply_apply _ _

theorem values_cut (J : DefiningIdeal R) (n : ℕ) (i : A ≤ B)
    (s : Coherence.Sec (closedModule (thick J n)) B) (p : J.pre A) :
    (values J n A (Coherence.cut (closedModule (thick J n)) i s)).val p =
      (values J n B s).val ⟨p.val,i p.property⟩ := rfl


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
