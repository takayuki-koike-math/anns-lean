module

public import ANNSUedaBridge.FormalJetFunctorRepresentative

/-! # ANNS IV.2.21, 25–26. How the formal pullback acts on an arbitrary target open -/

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

open CategoryTheory.Limits
open FormalSpace.Colimit

/-- The finite pullbacks used to evaluate the formal pullback. -/
def jetCocone (f : A ⟶ B) : Cocone (spaces A.I) :=
  (Cocone.precompose (towerMap f)).obj (cocone B.I)

theorem jetCocone_app (f : A ⟶ B) (n : ℕ) :
    (jetCocone f).ι.app n = finiteMap f n ≫ B.toFormal n := rfl

theorem formalMap_desc (f : A ⟶ B) : formalMap f = Colimit.desc (jetCocone f) := rfl

variable (f : A ⟶ B) {U : Opens B.formalJet.obj.space}

theorem formalMap_sections (t : Sections B.formalJet.obj.space U) :
    (formalMap f).val.c.app (op U) t = Colimit.sections (jetCocone f) U t := rfl

/-- On each inverse image open this is exactly the limit of the finite
pullbacks, with the inverse images identified by the common base map. -/
theorem formalMap_sections_iff (t : Sections B.formalJet.obj.space U)
    (a : Model.Sec A.I (pullOpen (jetCocone f) U)) :
    a = (formalMap f).val.c.app (op U) t ↔
      ∀ n, JetStage.restrict A.I n (eqToHom (legOpen_eq (jetCocone f) n U))
        (cut A.I n (pullOpen (jetCocone f) U) a) = readLeg (jetCocone f) n t :=
  Colimit.sections_iff (jetCocone f) t a

theorem formalMap_stalk (p : A.I.base) (n : ℕ)
    (a : LocalRing B.formalJet.obj ((formalMap f).val.base p)) :
    reduction A.I p n ((formalMap f).val.stalkMap p a) = pointPull (jetCocone f) n p a :=
  Colimit.desc_reduction (jetCocone f) p n a

end ANM
end
end ANNS.ChapterIV