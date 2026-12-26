module

public import ANNSUedaBridge.JetRestrictionFamilies

/-! # ANNS IV.2.27, IV.2.30. The locally convex final topology of the representative Čech quotients -/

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


attribute [local instance] stageScalar stageTopology stageAdd

variable {B : Type*} {h : IsComplexSpace R} (D : B → ChartFamily h J)
    (m : Coherent M) (q : ℕ)

/-- Locally convex final topology, with the actual Čech quotient at each stage.
No separated quotient of the inductive limit is taken. -/
abbrev familyTopology : TopologicalSpace (onCenter J M q) :=
  JetTopology.finalTopology (fun i => stageMap m q (D i))

theorem family_add :
    let _ := familyTopology D m q
    IsTopologicalAddGroup (onCenter J M q) :=
  JetTopology.additive (fun i => stageMap m q (D i))

theorem family_poly :
    let _ := familyTopology D m q
    PolynormableSpace ℂ (onCenter J M q) :=
  JetTopology.polynormable (fun i => stageMap m q (D i))

theorem leg_continuous (i : B) :
    let _ := familyTopology D m q
    Continuous (stageMap m q (D i)) := by
  let _ := familyTopology D m q
  have : ∀ j : B, IsTopologicalAddGroup (stageGroup m q (D j)) :=
    fun j => stageAdd _ _ _
  exact JetTopology.continuous_leg (fun j => stageMap m q (D j)) i

theorem family_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [PolynormableSpace ℂ E] (f : onCenter J M q →ₗ[ℂ] E) :
    let _ := familyTopology D m q
    Continuous f ↔ ∀ i, Continuous (f.comp (stageMap m q (D i))) := by
  have : ∀ j : B, IsTopologicalAddGroup (stageGroup m q (D j)) :=
    fun j => stageAdd _ _ _
  exact JetTopology.final_iff (fun j => stageMap m q (D j)) f

/-- All finite Stein families form a cofinal choice, by family_inside. -/
abbrev germTopology (h : IsComplexSpace R) (J : DefiningIdeal R) (m : Coherent M) (q : ℕ) :=
  familyTopology (id : ChartFamily h J → ChartFamily h J) m q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
