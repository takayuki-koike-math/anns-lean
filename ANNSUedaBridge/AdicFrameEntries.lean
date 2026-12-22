module

public import ANNSUedaBridge.FormalCompareTheorem
public import ANNSUedaBridge.AdicSheafRegular

/-! # ANNS IV.6.1–4 and IV.6.15. Completed local frames have invertible entries in the full towers -/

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

open Change Change.Tower
namespace Completed
variable {D : DefiningIdeal L.object} (a : P.Completed J)

def entries (i : I) (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i) : Tower.Limit (J.atPoint x) :=
  ⟨fun n => ((a.frame n).val i x hx hi).val,fun n m h => a.compatible n m h i x hx hi⟩

theorem law (i j : I) (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    Tower.of _ (germ L x (P.g i j)) * a.entries j x hx hj = a.entries i x hx hi := by
  apply Tower.ext
  intro n
  exact (a.frame n).glues i j x hx hi hj

def inverse (i : I) (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i) : Tower.Limit (J.atPoint x) := by
  refine ⟨fun n => (((a.frame n).val i x hx hi)⁻¹).val,?_⟩
  intro n m h
  let u := (a.frame n).val i x hx hi
  let v := (a.frame m).val i x hx hi
  have t : Units.map (down J x h).toMonoidHom u = v := Units.ext (a.compatible n m h i x hx hi)
  exact congrArg Units.val ((map_inv (Units.map (down J x h).toMonoidHom) u).trans (congrArg Inv.inv t))

def entryUnit (i : I) (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i) :
    (Tower.Limit (J.atPoint x))ˣ where
  val := a.entries i x hx hi
  inv := a.inverse i x hx hi
  val_inv := Tower.ext fun n => ((a.frame n).val i x hx hi).val_inv
  inv_val := Tower.ext fun n => ((a.frame n).val i x hx hi).inv_val

end Completed
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
