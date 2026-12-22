module

public import ANNSUedaBridge.FiniteJetStalkLift

/-! # ANNS IV.2.4. The limit of the stalks and its canonical comparison -/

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
namespace JetStage


open CategoryTheory.Limits

open TopCat.Presheaf

def ringLimit (J : DefiningIdeal R) (p : C) : IsLimit (ringCone J p) where
  lift s := CommRingCat.ofHom (completeReading s)
  fac s n := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fun a => read_component s n.unop a
  uniq s f w := complete_unique s f w

def imageCone (J : DefiningIdeal R) (p : C) : Cone (finiteStalks J p) :=
  (stalks (R:=R) p).mapCone (cone J C)

theorem comparison (J : DefiningIdeal R) (p : C) :
    (ringLimit J p).lift (imageCone J p) = CommRingCat.ofHom (Model.value J p).hom := by
  symm
  refine (ringLimit J p).uniq (imageCone J p) (CommRingCat.ofHom (Model.value J p).hom) ?_
  intro n
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply (stalkEquiv J n.unop p).injective
  exact (read_evaluation J n.unop p ((Model.value J p).hom a)).trans
    (compare_finite J n.unop p a).symm

def germComparison (J : DefiningIdeal R) (p : C) :
    (imageCone J p).pt ⟶ (ringCone J p).pt :=
  (ringLimit J p).lift (imageCone J p)

theorem germComparison_apply (J : DefiningIdeal R) (p : C)
    (a : (Model.presheaf J C).stalk p) : germComparison J p a = (Model.value J p).hom a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (comparison J p)) a

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
