module

public import ANNSUedaBridge.JetComparisonFunctorial

/-! # ANNS IV.2.28. The natural isomorphism on the full subcategory of coherent sheaves -/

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
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule



/-- The formal cohomology functor, before restricting to coherent representatives. -/
def formalFunctor (J : DefiningIdeal R) (q : ℕ) : Sh R ⥤ ModuleCat ℂ where
  obj M := ModuleCat.of ℂ (onFormal J M q)
  map f := ModuleCat.ofHom (formalMap J f q)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom
      ((completion J ⋙ additive (object J) ⋙ groups J.base q).map_id M) x
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have t := ConcreteCategory.congr_hom
      ((completion J ⋙ additive (object J) ⋙ groups J.base q).map_comp f g) x
    exact t

def towerFunctor (J : DefiningIdeal R) (q : ℕ) : Sh R ⥤ ℕᵒᵖ ⥤ ModuleCat ℂ where
  obj M := linearJets J M q
  map f := linearJetsMap J f q
  map_id M := by
    apply NatTrans.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let t := Powers.finiteStage J n.unop ⋙ additive R ⋙ invImage J ⋙ groups J.base q
    exact ConcreteCategory.congr_hom (t.map_id M) x
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let t := Powers.finiteStage J n.unop ⋙ additive R ⋙ invImage J ⋙ groups J.base q
    have e := ConcreteCategory.congr_hom (t.map_comp f g) x
    exact e

/-- The natural isomorphism (283) on the full subcategory of coherent modules. -/
def natural_283 (A : ANM) [CompactSpace A.center.space] (q : ℕ) :
    (coherentModules A.X).ι ⋙ formalFunctor A.I q ≅
      (coherentModules A.X).ι ⋙ towerFunctor A.I q ⋙ lim :=
  NatIso.ofComponents (fun F => module_283 A (F:=F.obj) F.property q)
    (fun {F G} f => module_283_natural A F.property G.property f.hom q)

theorem natural_283_component (A : ANM) [CompactSpace A.center.space] (q : ℕ)
    (F : (coherentModules A.X).FullSubcategory) :
    (natural_283 A q).hom.app F = (module_283 A F.property q).hom := rfl

end JetCohomology
end ANNS.ChapterIV.SteinLimit
