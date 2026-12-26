module

public import ANNSUedaBridge.IdealGradeNotation
public import ANNSUedaBridge.FormalIVExtensionComposition
public import ANNSUedaBridge.FormalClosedDirect

/-! # ANNS IV.2.5. Changing base for the ideal module -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace IdealGrade

open LocRingSpC Resolution
attribute [local instance] OpenLift.incl_open
variable {R S T L : LocRingSpC} {A B : ANM}


/-- Pullback of modules, using the underlying ringed map. -/
abbrev baseChange (f : T ⟶ R) := Modules.inverse (Cartier.Pullback.ringed f)

def changeComp (f : T ⟶ S) (g : S ⟶ R) :
    baseChange (f ≫ g) ≅ baseChange g ⋙ baseChange f :=
  let a := Modules.proposition_3_99_ii (Cartier.Pullback.ringed f)
  let b := Modules.proposition_3_99_ii (Cartier.Pullback.ringed g)
  (Modules.proposition_3_99_ii (Cartier.Pullback.ringed (f ≫ g))).leftAdjointUniq
    ((b.comp a).ofNatIsoRight (directComp _ _))

theorem maps_sections (f : T ⟶ R) (J : DefiningIdeal R) (U : Opens R.space)
    (a : Coherence.Sec J.asModule U) :
    f.val.c.app (op U) a.val ∈ (extendIdeal f J).onOpen (Cartier.Pullback.pre f U) := by
  intro x hx
  change germAt T hx (f.val.c.app (op U) a.val) ∈
    Ideal.map (Cartier.Pullback.sharp f x) (J.atPoint (f.val.base x))
  rw [← show Cartier.Pullback.sharp f x (germAt R (show f.val.base x ∈ U from hx) a.val) =
    germAt T hx (f.val.c.app (op U) a.val) from
      PresheafedSpace.stalkMap_germ_apply f.val.toHom U x hx a.val]
  exact Ideal.mem_map_of_mem _ (J.germ_mem hx a.property)

abbrev directIdeal (f : T ⟶ R) (J : DefiningIdeal R) : Sh R :=
  (Modules.direct (Cartier.Pullback.ringed f)).obj (extendIdeal f J).asModule

def sendIdeal (f : T ⟶ R) (J : DefiningIdeal R) : J.asModule ⟶ directIdeal f J where
  val := {
    app U := ModuleCat.ofHom (X:=J.asModule.val.obj U) (Y:=(directIdeal f J).val.obj U)
      { toFun := fun a => ⟨f.val.c.app U a.val,maps_sections f J U.unop a⟩
        map_add' := fun a b => Subtype.ext (map_add (f.val.c.app U).hom a.val b.val)
        map_smul' := fun a b => Subtype.ext (map_mul (f.val.c.app U).hom a b.val) }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      let t : Coherence.Sec J.asModule U.unop := s
      exact ConcreteCategory.congr_hom (f.val.c.naturality i) t.val }

def pullIdeal (f : T ⟶ R) (J : DefiningIdeal R) :
    (baseChange f).obj J.asModule ⟶ (extendIdeal f J).asModule :=
  (Modules.homEquiv (Cartier.Pullback.ringed f) J.asModule _).symm (sendIdeal f J)

end IdealGrade
end ANNS.ChapterIV.SteinLimit
