module

public import ANNSUedaBridge.JetRestrictionProposition
public import ANNS.ChapterIII.BumpLeray
public import ANNS.ChapterII.CechAmbientTransition
public import ANNS.ChapterIII.CechRefinementEquiv

/-! # ANNS IV.2.27, IV.2.30. The analytic Čech maps are the canonical open-to-germ maps -/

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
attribute [local instance] stageScalar stageTopology stageAdd
variable {h : IsComplexSpace R} {V : κ → Opens R.space}


open Along

theorem onUnion (m : Coherent M) (b : Panels h J U) :
    OnUnion ((additive R).obj M) U :=
  Bumping.on_union (X:=OkaSpace.analytic h) (M:=M) ((coherent_iff_oka _).mp m) b.stein

theorem separated_open (h : IsComplexSpace R) (W : Opens R.space) :
    T2Space (TopCat.of (W : Set R.space)) :=
  let _ := h.hausdorff
  inferInstanceAs (T2Space W)

theorem para_open (h : IsComplexSpace R) (W : Opens R.space) :
    ParacompactSpace (TopCat.of (W : Set R.space)) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  let _ : MetricSpace R.space := TopologicalSpace.metrizableSpaceMetric R.space
  exact inferInstanceAs (ParacompactSpace W)

/-- The class at a neighborhood stage is the usual class in ambient Ext. -/
def openClass (m : Coherent M) (b : Panels h J U) (q : ℕ) :
    CoherentCech.Classes h m U q ≃+ Along.ambient ((additive R).obj M) (iSup U) q :=
  let _ := separated_open h (iSup U)
  let _ := para_open h (iSup U)
  (CoherentCech.ordered h m U q).trans (Along.ambientEquiv (onUnion m b) q)

theorem openClass_leg (m : Coherent M) (b : Panels h J U) (q : ℕ)
    (z : CoherentCech.Classes h m U q) :
    theta (X:=R.space.toTopCat) (Z:=J.support) b.covers ((additive R).obj M) q
      (openClass m b q z) = leg b m q z := by
  let _ := separated_open h (iSup U)
  let _ := para_open h (iSup U)
  exact ambientEquiv_represents (onUnion m b) (CoherentCech.ordered h m U q z) _ _

end JetCohomology
end ANNS.ChapterIV.SteinLimit
