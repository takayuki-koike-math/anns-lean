module

public import ANNSUedaBridge.JetRestrictionMorphisms

/-! # ANNS IV.2.27, IV.2.30. Continuity for each representative neighborhood with its Čech quotient topology -/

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

variable {h : IsComplexSpace R}

def classMapOf (h : IsComplexSpace R) (hm : Coherent M) (hn : Coherent N)
    (f : M ⟶ N) (U : ι → Opens R.space) (q : ℕ) :
    CoherentCech.Classes h hm U q → CoherentCech.Classes h hn U q :=
  let _ := CoherentCech.models h hm
  let _ := CoherentCech.models h hn
  onQuotient (B:=OkaSpace.analytic h) f U q

theorem classMapOf_continuous (h : IsComplexSpace R) (hm : Coherent M)
    (hn : Coherent N) (f : M ⟶ N) (U : ι → Opens R.space) (q : ℕ) :
    let _ := CoherentCech.topology h hm U q
    let _ := CoherentCech.topology h hn U q
    Continuous (classMapOf h hm hn f U q) :=
  let _ := CoherentCech.models h hm
  let _ := CoherentCech.models h hn
  continuous_quotient (B:=OkaSpace.analytic h) f U q

theorem leg_natural (b : Panels h J U) (m : Coherent M) (l : Coherent N)
    (f : M ⟶ N) (q : ℕ) (a : CoherentCech.Classes h m U q) :
    leg b l q (classMapOf h m l f U q a) =
      centerMap J f q (leg b m q a) := by
  change toSupport b ((additive R).obj N) q
      (CoherentCech.ordered h l U q ((CoherentCech.ordered h l U q).symm
        (hm U ((additive R).map f) q (CoherentCech.ordered h m U q a)))) = _
  rw [AddEquiv.apply_symm_apply]
  exact toSupport_natural b ((additive R).map f) q (CoherentCech.ordered h m U q a)

open scoped ANNS.ChapterIII.SectionTopology
theorem class_properties {B : AnalyticSpace} (E : SheafOfModules.{0} B.R)
    [Cech.Models E] (W : ι → Opens B) (q : ℕ) :
    IsTopologicalAddGroup (Cech.Classes E W q) ∧ ContinuousSMul ℂ (Cech.Classes E W q) :=
  ⟨inferInstance,inferInstance⟩

theorem classes_group (h : IsComplexSpace R) (m : Coherent M)
    (U : ι → Opens R.space) (q : ℕ) :
    let _ := CoherentCech.topology h m U q
    IsTopologicalAddGroup (CoherentCech.Classes h m U q) := by
  let _ := CoherentCech.models h m
  exact (class_properties (B:=OkaSpace.analytic h) M U q).1

theorem classes_smul (h : IsComplexSpace R) (m : Coherent M)
    (U : ι → Opens R.space) (q : ℕ) :
    let _ := CoherentCech.scalars h m U q
    let _ := CoherentCech.topology h m U q
    ContinuousSMul ℂ (CoherentCech.Classes h m U q) := by
  let _ := CoherentCech.models h m
  exact (class_properties (B:=OkaSpace.analytic h) M U q).2

theorem stage_continuous [Finite ι] (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (b : Panels h J U) (q n : ℕ)
    [TopologicalSpace (onJet J M q n)] [IsTopologicalAddGroup (onJet J M q n)]
    [ContinuousSMul ℂ (onJet J M q n)] :
    let _ := CoherentCech.scalars h hm U q
    let _ := CoherentCech.topology h hm U q
    Continuous ((rhoLinear J M q n).comp (leg b hm q)) := by
  let a := Powers.quotient_coherent h hj hm n
  let _ := CoherentCech.models h a
  let _ := CoherentCech.scalars h hm U q
  let _ := CoherentCech.topology h hm U q
  let _ := CoherentCech.scalars h a U q
  let _ := CoherentCech.topology h a U q
  have := finite_panels hj hm k b q n
  have := separated_panels hj hm k b q n
  let _ := classes_group h a U q
  let _ := classes_smul h a U q
  let f : CoherentCech.Classes h a U q →ₗ[ℂ] onJet J M q n := leg b a q
  have g : Continuous f := f.continuous_of_finiteDimensional
  exact (g.comp (classMapOf_continuous h hm a (Powers.proj J M n) U q)).congr
    (fun x => leg_natural b hm a (Powers.proj J M n) q x)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
