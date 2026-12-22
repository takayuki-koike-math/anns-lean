module

public import ANNSUedaBridge.FiniteModelProposition
public import ANNSUedaBridge.FormalColimitProposition
public import ANNSUedaBridge.FormalAdicProposition

/-! # ANNS IV.2.21, 25–26. The completed jet of a model and the map induced by a germ -/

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

/-- Definition IV.2.21. Proposition IV.2.18 supplies both the analytic
intrinsic stages and completeness. -/
abbrev formalJet (A : ANM) : Intrinsic.FCS := FormalSpace.asFormal A.complex A.coherent

abbrev toFormal (A : ANM) (n : ℕ) : (A.jet n).obj ⟶ A.formalJet.obj :=
  projectMap A.I n

abbrev formalIn (A : ANM) : A.formalJet.obj ⟶ A.X :=
  FormalSpace.inclusionMap A.I

theorem toFormal_over (A : ANM) (n : ℕ) :
    A.toFormal n ≫ A.formalIn = A.jetIn n := projectMap_over A.I n

theorem formal_centered (A : ANM) : A.Centered A.formalIn := fun p => p.property

/-- The unique map of formal spaces induced by all the finite jet maps. -/
def formalMap (f : A ⟶ B) : A.formalJet.obj ⟶ B.formalJet.obj :=
  Colimit.induce (towerMap f)

theorem formalMap_finite (f : A ⟶ B) (n : ℕ) :
    A.toFormal n ≫ formalMap f = finiteMap f n ≫ B.toFormal n :=
  Colimit.induce_fac (towerMap f) n

theorem formalMap_iff (f : A ⟶ B) (u : A.formalJet.obj ⟶ B.formalJet.obj) :
    u = formalMap f ↔ ∀ n, A.toFormal n ≫ u = finiteMap f n ≫ B.toFormal n := by
  constructor
  · rintro rfl
    exact formalMap_finite f
  · intro h
    exact Colimit.hom_ext (fun n => (h n).trans (formalMap_finite f n).symm)

theorem formalMap_id (A : ANM) : formalMap (𝟙 A) = 𝟙 A.formalJet.obj := by
  rw [formalMap,towerMap_id,Colimit.induce_id]
  rfl

theorem formalMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    formalMap (f ≫ g) = formalMap f ≫ formalMap g := by
  rw [formalMap,towerMap_comp,Colimit.induce_comp]
  rfl

/-- Proposition IV.2.25 with the full subcategory of formal complex spaces
as the target. -/
def proposition_2_25 : ANM ⥤ Intrinsic.FCS where
  obj := formalJet
  map f := ObjectProperty.homMk (formalMap f)
  map_id A := Intrinsic.forgetful.map_injective (formalMap_id A)
  map_comp f g := Intrinsic.forgetful.map_injective (formalMap_comp f g)

theorem proposition_2_25_map (f : A ⟶ B) :
    (proposition_2_25.map f).hom = formalMap f := rfl

end ANM
end
end ANNS.ChapterIV