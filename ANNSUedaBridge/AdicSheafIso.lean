module

public import ANNSUedaBridge.AdicSheafMorphism

/-! # ANNS IV.6.1–4 and IV.6.15. The natural isomorphism between the two formal structure sheaves -/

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
namespace Model

variable (q : Finer J D)

def compareSec (v : Finer D J) (U : Opens C) : Sec J U ≃+* Sec D U where
  __ := convert q U
  invFun := convert v U
  left_inv := invert q v
  right_inv := invert v q

def comparePresheaf (v : Finer D J) (C : Set R.space) : presheaf J C ≅ presheaf D C :=
  NatIso.ofComponents (fun U => (compareSec q v U.unop).toCommRingCatIso)
    (fun _ => rfl)

def iso (v : Finer D J) (C : Set R.space) : completed J C ≅ completed D C :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of C)) CommRingCat).preimageIso
    (comparePresheaf q v C)

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
