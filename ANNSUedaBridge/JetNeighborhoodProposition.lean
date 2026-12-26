module

public import ANNSUedaBridge.JetNeighborhoodAction
public import ANNSUedaBridge.JetNeighborhoodFormula
public import ANNSUedaBridge.JetNeighborhoodNatural

/-! # ANNS IV.2.27, IV.2.30. Restriction and separation on the natural topology of open cohomology -/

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


abbrev chartOpen (P : ChartFamily h J) : Along.Neighborhood (X:=R.space.toTopCat) J.support :=
  ⟨P.area,P.data.covers⟩

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X} (hF : Coherent F)
    {B : Type*} (D : B → ChartFamily A.complex A.I) (q : ℕ)

theorem stage_to_germ (P : ChartFamily A.complex A.I) (x : openH F q P) :
    (germIso A F q).hom (colimit.ι (neighborhoodGroups A.I F q) (op (chartOpen P)) x) =
      openLeg hF q P x :=
  (germIso_apply A F q (chartOpen P) x).trans (openLeg_eq hF q P x).symm

theorem represent (d : CofinalAreas D) (x : onCenter A.I F q) :
    ∃ i, ∃ y : openH F q (D i), openLeg hF q (D i) y = x := by
  obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (germIso A F q).hom).2 x
  obtain ⟨V,y,rfl⟩ := Concrete.colimit_exists_rep (neighborhoodGroups A.I F q) z
  obtain ⟨i,t⟩ := d V.unop.val V.unop.property
  refine ⟨i,Along.restriction t y,?_⟩
  rw [openLeg_eq]
  exact (Along.theta_res _ V.unop.property t y).trans (germIso_apply A F q V.unop y).symm

theorem natural_2_27 (n : ℕ) :
    let _ := naturalTopology D hF q
    let _ := jetTopology A.I F q n
    FiniteDimensional ℂ (onJet A.I F q n) ∧ T2Space (onJet A.I F q n) ∧
      Continuous (rhoLinear A.I F q n) := by
  rw [natural_eq_family]
  exact ⟨(proposition_2_27_target A hF q n).1,(proposition_2_27_target A hF q n).2,
    continuous_rho D hF q A.coherent (compact_support_of_center A) n⟩

theorem natural_2_30_iii (d : CofinalAreas D)
    (hs : ¬ @T2Space (onCenter A.I F q) (naturalTopology D hF q)) :
    Kfor A.I F q ≠ ⊥ := by
  rw [natural_eq_germ D hF q (compact_support_of_center A) d] at hs
  exact proposition_2_30_iii A hF q hs

/-- The topology for IV.2.27 and IV.2.30 is obtained from an actual
shrinking sequence on the chosen representative. -/
theorem realized_topology :
    ∃ E : ℕ → ChartFamily A.complex A.I, CofinalAreas E ∧
      (∀ i, Along.Smaller (asStage hF (E (i+1))) (asStage hF (E i))) ∧
      Antitone (fun i => (E i).area) ∧
      naturalTopology E hF q = germTopology A.complex A.I hF q := by
  obtain ⟨E,e,s,a⟩ := cofinal_sequence A.complex (compact_support_of_center A) hF
  exact ⟨E,e,s,a,natural_eq_germ E hF q (compact_support_of_center A) e⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
