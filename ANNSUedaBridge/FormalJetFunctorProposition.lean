module

public import ANNSUedaBridge.FormalJetFunctorSections

/-! # ANNS IV.2.21, 25–26. Specified compatible isomorphisms at every order and at the formal level -/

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

open JetStage FormalSpace
variable {m n : ℕ}

/-- The map of formal jets associated to the specified model isomorphism. -/
def formalIso (e : A ≅ B) : A.formalJet ≅ B.formalJet :=
  proposition_2_25.mapIso e

theorem formalIso_hom (e : A ≅ B) : (formalIso e).hom.hom = formalMap e.hom := rfl

theorem formalIso_inv (e : A ≅ B) : (formalIso e).inv.hom = formalMap e.inv := rfl

/-- Proposition IV.2.26, compatibility for a *specified* isomorphism.
All the finite maps come from the same germ and agree with the formal
map and its inverse along the analytic embeddings. -/
theorem proposition_2_26_iso (e : A ≅ B) :
    (∀ {m n : ℕ} (h : m ≤ n), JetStage.inclusion A.I h ≫ (finiteIso e n).hom.hom =
      (finiteIso e m).hom.hom ≫ JetStage.inclusion B.I h) ∧
    (∀ n, A.toFormal n ≫ (formalIso e).hom.hom = (finiteIso e n).hom.hom ≫ B.toFormal n) ∧
    (∀ n, B.toFormal n ≫ (formalIso e).inv.hom = (finiteIso e n).inv.hom ≫ A.toFormal n) :=
  ⟨fun h => finiteIso_natural e h,formalMap_finite e.hom,formalMap_finite e.inv⟩

/-- Proposition IV.2.26, independence of both classes. -/
theorem proposition_2_26 (h : A.space = B.space) :
    (∀ n, toSkeleton (A.jet n) = toSkeleton (B.jet n)) ∧
    toSkeleton A.formalJet = toSkeleton B.formalJet :=
  ⟨fun n => toSkeleton_eq_toSkeleton_iff.mpr (independent_finite h n),
    congr_toSkeleton_of_iso (formalIso (Skeleton.isoOfEq h))⟩

end ANM

namespace AnalyticNeighborhoodSpace

/-- Definition IV.2.21. The model-independent isomorphism class. -/
def formalJet (X : AnalyticNeighborhoodSpace) : Skeleton Intrinsic.FCS :=
  ANM.proposition_2_25.mapSkeleton.obj X

theorem formalJet_space (A : ANM) :
    A.space.formalJet = toSkeleton A.formalJet :=
  ANM.proposition_2_25.mapSkeleton_obj_toSkeleton A

theorem formalJet_eq {A : ANM} {X : AnalyticNeighborhoodSpace} (h : A.space = X) :
    X.formalJet = toSkeleton A.formalJet := h ▸ formalJet_space A

theorem all_jets {A : ANM} {X : AnalyticNeighborhoodSpace} (h : A.space = X) :
    (∀ n, X.jet n = toSkeleton (A.jet n)) ∧ X.formalJet = toSkeleton A.formalJet :=
  ⟨jet_eq h,formalJet_eq h⟩

end AnalyticNeighborhoodSpace
end
end ANNS.ChapterIV