module

public import ANNSUedaBridge.JetRestrictionTrace

/-! # ANNS IV.2.27, IV.2.30. Continuous morphisms on Čech quotients for arbitrary families -/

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
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert Oka.Transfer

section General
open ANNS.ChapterIII.SectionTopology.Cech
variable {B : AnalyticSpace} {E G : SheafOfModules.{0} B.R} [Models E] [Models G]
    (f : E ⟶ G) (W : ι → Opens B) (q : ℕ)

abbrev changeCoeff (f : E ⟶ G) :=
  (SheafOfModules.toSheaf B.R).map f

def onCycles (x : Cycles E W q) : Cycles G W q :=
  ⟨cm W (changeCoeff f) q x.val, by
    change d (ab G) W q (cm W (changeCoeff f) q x.val) = 0
    have e : d (ab E) W q x.val = 0 := x.property
    rw [d_cm,e,map_zero]⟩

theorem continuous_cycles : Continuous (onCycles f W q) := by
  apply Continuous.subtype_mk
  apply continuous_pi (A := fun t : Fin (q+1) → ι => Oka.Transfer.Sec G (patch W t))
  intro t
  exact ((structures E).continuous_action (structures G) f (patch W t)).comp
    ((continuous_apply t).comp continuous_subtypeVal)

def onQuotient (x : Classes E W q) : Classes G W q :=
  (ordered G W q).symm (hm W (changeCoeff f) q (ordered E W q x))

theorem onQuotient_mk (x : Cycles E W q) :
    onQuotient f W q (classMap E W q x) = classMap G W q (onCycles f W q x) := by
  apply (ordered G W q).injective
  rw [onQuotient,AddEquiv.apply_symm_apply,ordered_class,cl_cm,ordered_class]
  rfl

theorem continuous_quotient : Continuous (onQuotient f W q) := by
  apply (boundaries E W q).range.isQuotientMap_mkQ.continuous_iff.mpr
  have g : Continuous (classMap G W q) :=
    (boundaries G W q).range.isQuotientMap_mkQ.continuous
  exact (g.comp (continuous_cycles f W q)).congr fun x => (onQuotient_mk f W q x).symm
end General

end JetCohomology
end ANNS.ChapterIV.SteinLimit
