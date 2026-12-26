module

public import ANNSUedaBridge.JetNeighborhoodProposition

/-! # ANNS IV.2.27, IV.2.30. The stable quotient with the natural topology of a chosen shrinking family -/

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


open scoped QuotientGroup

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X} (hF : Coherent F)
    {B : Type*} (D : B → ChartFamily A.complex A.I) (q : ℕ)

theorem natural_2_30_i (d : CofinalAreas D) (hf : FiniteDimensional ℂ (onCenter A.I F q)) :
    let _ := naturalTopology D hF q
    let _ := jetTopology A.I F q
    ∃ k, ∀ n ≥ k, Kfor A.I F q = jetKernel A.I F q n ∧
      ∃ e : (onCenter A.I F q ⧸ Kfor A.I F q) ≃L[ℂ] (rhoLinear A.I F q n).range,
        ∀ x : onCenter A.I F q, (e (Submodule.Quotient.mk x)).val = rhoLinear A.I F q n x := by
  rw [natural_eq_germ D hF q (compact_support_of_center A) d]
  exact proposition_2_30_i A hF q hf

theorem natural_cofinal (d : CofinalAreas D) :
    naturalTopology D hF q = germTopology A.complex A.I hF q :=
  natural_eq_germ D hF q (compact_support_of_center A) d

end JetCohomology
end ANNS.ChapterIV.SteinLimit
