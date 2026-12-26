module

public import ANNSUedaBridge.JetNeighborhoodCommon

/-! # ANNS IV.2.27, IV.2.30. Any cofinal shrinking family gives the same final topology -/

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


variable {B C : Type*}

def CofinalAreas (D : B → ChartFamily h J) : Prop :=
  ∀ W : Opens R.space, J.support ⊆ W → ∃ i, (D i).area ≤ W

theorem all_cofinal (h : IsComplexSpace R) (k : IsCompact J.support) :
    CofinalAreas (id : ChartFamily h J → ChartFamily h J) :=
  fun W a => family_inside h k W a

variable (D : B → ChartFamily h J) (E : C → ChartFamily h J) (m : Coherent M) (q : ℕ)

theorem stage_continuous_of_cofinal (d : CofinalAreas D) (P : ChartFamily h J) :
    let _ := familyTopology D m q
    Continuous (stageMap m q P) := by
  let _ := familyTopology D m q
  obtain ⟨i,a⟩ := d P.area P.data.covers
  exact ((leg_continuous D m q i).comp (P.transition (D i) a m q).continuous).congr
    (P.transition_leg (D i) a m q)

theorem final_le_of_cofinal (e : CofinalAreas E) :
    familyTopology D m q ≤ familyTopology E m q := by
  let _ := familyTopology E m q
  let _ := family_poly E m q
  have a := (family_iff D m q (LinearMap.id (M:=onCenter J M q) (R:=ℂ))).mpr
    (fun i => stage_continuous_of_cofinal E m q e (D i))
  exact continuous_id_iff_le.mp a

theorem topology_cofinal (d : CofinalAreas D) (e : CofinalAreas E) :
    familyTopology D m q = familyTopology E m q :=
  le_antisymm (final_le_of_cofinal D E m q e) (final_le_of_cofinal E D m q d)

/-- Every cofinal shrinking family as in IV.1.39 gives the topology used
in IV.2.27 and IV.2.30. No hypothesis on refinement indices is necessary. -/
theorem shrinking_topology (k : IsCompact J.support) (d : CofinalAreas D) :
    familyTopology D m q = germTopology h J m q :=
  topology_cofinal D id m q d (all_cofinal h k)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
