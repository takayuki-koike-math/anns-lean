module

public import ANNSUedaBridge.FiniteModelCenter

/-! # ANNS IV.2.1, 3. The isomorphism class of the finite jet and specified changes of model -/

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

open JetStage
variable {m n : ℕ}

/-- A chosen isomorphism induces an isomorphism in the category of
complex spaces at every order. -/
def finiteIso (e : A ≅ B) (n : ℕ) : A.jet n ≅ B.jet n :=
  (proposition_2_3 n).mapIso e

theorem finiteIso_hom (e : A ≅ B) (n : ℕ) :
    (finiteIso e n).hom.hom = finiteMap e.hom n := rfl

theorem finiteIso_inv (e : A ≅ B) (n : ℕ) :
    (finiteIso e n).inv.hom = finiteMap e.inv n := rfl

theorem finiteIso_natural (e : A ≅ B) (h : m ≤ n) :
    JetStage.inclusion A.I h ≫ (finiteIso e n).hom.hom =
      (finiteIso e m).hom.hom ≫ JetStage.inclusion B.I h :=
  finiteMap_natural e.hom h

theorem independent_finite (h : A.space = B.space) (n : ℕ) :
    Nonempty (A.jet n ≅ B.jet n) :=
  ⟨finiteIso (Skeleton.isoOfEq h) n⟩

end ANM

namespace AnalyticNeighborhoodSpace

/-- Definition IV.2.1, independent of every choice of a model. -/
def jet (X : AnalyticNeighborhoodSpace) (n : ℕ) : Skeleton CpxSp :=
  (ANM.proposition_2_3 n).mapSkeleton.obj X

theorem jet_space (A : ANM) (n : ℕ) : A.space.jet n = toSkeleton (A.jet n) :=
  (ANM.proposition_2_3 n).mapSkeleton_obj_toSkeleton A

theorem jet_eq {A : ANM} {X : AnalyticNeighborhoodSpace} (h : A.space = X) (n : ℕ) :
    X.jet n = toSkeleton (A.jet n) := h ▸ jet_space A n

end AnalyticNeighborhoodSpace
end
end ANNS.ChapterIV