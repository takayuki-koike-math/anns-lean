module

public import ANNSUedaBridge.FormalModuleStable
public import ANNSUedaBridge.FormalModuleUnit
public import ANNSUedaBridge.FormalModuleSupport

/-! # ANNS IV.2.19. Finite terms are inverse images along the topological inclusion -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

abbrev additive (R : LocRingSpC) : Sh R ⥤ R.space.toTopCat.Sheaf AddCommGrpCat.{0} :=
  SheafOfModules.toSheaf.{0} (ComplexGeometry.structureSheaf R)

abbrev invImage (J : DefiningIdeal R) := TopCat.Sheaf.pullback AddCommGrpCat.{0} J.j

def abUnit (J : DefiningIdeal R) (M : Sh R) :
    (additive R).obj M ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} J.j).obj
      ((additive (object J)).obj (sheaf J M)) :=
  (additive R).map (unit J M)

theorem abUnit_natural (J : DefiningIdeal R) (f : M ⟶ N) :
    (additive R).map f ≫ abUnit J N = abUnit J M ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} J.j).map
        ((additive (object J)).map (morphism J f)) := by
  have e := congrArg (fun t => (additive R).map t) (unit_natural J f)
  rw [Functor.map_comp,Functor.map_comp] at e
  exact e

def restrictionMap (J : DefiningIdeal R) (M : Sh R) :
    (invImage J).obj ((additive R).obj M) ⟶ (additive (object J)).obj (sheaf J M) :=
  (invImage J).map (abUnit J M) ≫
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} J.j).counit.app _

theorem restrictionMap_natural (J : DefiningIdeal R) (f : M ⟶ N) :
    (invImage J).map ((additive R).map f) ≫ restrictionMap J N =
      restrictionMap J M ≫ (additive (object J)).map (morphism J f) := by
  unfold restrictionMap
  rw [← Category.assoc,← Functor.map_comp,abUnit_natural,Functor.map_comp,
    Category.assoc,Category.assoc]
  exact congrArg (fun k => (invImage J).map (abUnit J M) ≫ k)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} J.j).counit.naturality
      ((additive (object J)).map (morphism J f)))

namespace Powers
variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
include h hj hm

theorem finite_push (n : ℕ) : IsIso (abUnit J (quotient J M n)) := by
  have a : ∀ U, IsIso ((abUnit J (quotient J M n)).hom.app U) :=
    fun U => (ConcreteCategory.isIso_iff_bijective _).mpr (stable h hj hm n U.unop)
  have t : IsIso ((sheafToPresheaf _ _).map (abUnit J (quotient J M n))) :=
    NatIso.isIso_of_isIso_app (abUnit J (quotient J M n)).hom
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

theorem finite_pull (n : ℕ) : IsIso (restrictionMap J (quotient J M n)) := by
  have := finite_push h hj hm n
  let e := OnSupport.fully (j := J.j) Topology.IsInducing.subtypeVal
  let _ := e.full
  let _ := e.faithful
  unfold restrictionMap
  infer_instance

/-- j⁻¹(M/I^(n+1) M), with the completed ring action on the right. -/
def inverseImageIso (n : ℕ) :
    (invImage J).obj ((additive R).obj (quotient J M n)) ≅
      (additive (object J)).obj (sheaf J (quotient J M n)) := by
  letI := finite_pull h hj hm n
  exact asIso (restrictionMap J _)
end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
