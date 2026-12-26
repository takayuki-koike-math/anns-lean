module

public import ANNSUedaBridge.GradeChangeAmbient

/-! # ANNS IV.2.5. The map of ideals on stalks -/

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


theorem value_germ (J : DefiningIdeal R) {U : Opens R.space} {x : R.space}
    (hu : x ∈ U) (a : Coherence.Sec J.asModule U) :
    value J x (atGerm J.asModule hu a) = germAt R hu a.val := by
  change (forgetStalk R x).symm (J.inclusion x (Coherence.germ _ hu a)) = _
  rw [RingEquiv.symm_apply_eq,DefiningIdeal.inclusion_germ]
  exact (forgetStalk_germ (R:=R) hu a.val).symm

abbrev along (f : T ⟶ R) (J : DefiningIdeal R) (x : T.space) :
    At J.asModule (f.val.base x) →+ At (R:=T) ((baseChange f).obj J.asModule) x :=
  PullUnit.unit (Cartier.Pullback.ringed f) x J.asModule

theorem along_germ (f : T ⟶ R) (J : DefiningIdeal R) {x : T.space} {U : Opens R.space}
    (h : f.val.base x ∈ U) (a : Coherence.Sec J.asModule U) :
    along f J x (atGerm J.asModule h a) =
      atGerm (R:=T) ((baseChange f).obj J.asModule)
        (show x ∈ Cartier.Pullback.pre f U from h)
        (PullbackStalk.pullSection (Cartier.Pullback.ringed f) J.asModule U a) :=
  PullbackStalk.one_germ (Cartier.Pullback.ringed f) x (U:=U) J.asModule h a

theorem section_eq (f : T ⟶ R) (J : DefiningIdeal R) (U : Opens R.space)
    (a : Coherence.Sec J.asModule U) :
    (pullIdeal f J).val.app (op (Cartier.Pullback.pre f U))
      (PullbackStalk.pullSection (Cartier.Pullback.ringed f) J.asModule U a) =
    (sendIdeal f J).val.app (op U) a := by
  have h := (Modules.homEquiv (Cartier.Pullback.ringed f) J.asModule
    (extendIdeal f J).asModule).apply_symm_apply (sendIdeal f J)
  exact congrArg (fun b : J.asModule ⟶ directIdeal f J => b.val.app (op U) a) h

theorem along_value (f : T ⟶ R) (J : DefiningIdeal R) (x : T.space)
    (z : At J.asModule (f.val.base x)) :
    value (extendIdeal f J) x (atMap (pullIdeal f J) x (along f J x z)) =
      Cartier.Pullback.sharp f x (value J (f.val.base x) z) := by
  obtain ⟨U,_,u,s,rfl⟩ := atGerm_exists J.asModule (B:=⊤) trivial z
  rw [along_germ,atGerm_map,section_eq,value_germ,value_germ]
  exact (PresheafedSpace.stalkMap_germ_apply f.val.toHom U x u s.val).symm

theorem along_onto (f : T ⟶ R) (J : DefiningIdeal R) (x : T.space)
    (h : Surjective (Cartier.Pullback.sharp f x)) : Surjective (along f J x) :=
  PullUnit.unit_onto (Cartier.Pullback.ringed f) x J.asModule h

theorem pullIdeal_bijective (f : T ⟶ R) (J : DefiningIdeal R) (x : T.space)
    (h : Bijective (Cartier.Pullback.sharp f x)) :
    Bijective (atMap (pullIdeal f J) x) := by
  constructor
  · intro s t e
    obtain ⟨a,rfl⟩ := along_onto f J x h.2 s
    obtain ⟨b,rfl⟩ := along_onto f J x h.2 t
    apply congrArg (along f J x)
    apply value_injective J _
    apply h.1
    rw [← along_value,← along_value,e]
  · intro z
    have m : value (extendIdeal f J) x z ∈ (extendIdeal f J).atPoint x := by
      rw [← value_range]
      exact ⟨z,rfl⟩
    rw [extended_stalk,Ideal.mem_map_iff_of_surjective _ h.2,← value_range] at m
    obtain ⟨_,⟨a,rfl⟩,e⟩ := m
    exact ⟨along f J x a,value_injective _ _ ((along_value f J x a).trans e)⟩

end IdealGrade
end ANNS.ChapterIV.SteinLimit
