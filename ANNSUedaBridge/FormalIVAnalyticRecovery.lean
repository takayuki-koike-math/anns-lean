module

public import ANNSUedaBridge.FormalIVAnalyticFamily

/-! # ANNS IV.2.16. The analytic modules are recovered by the canonical morphisms -/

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
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

namespace AnalyticFamily
variable (E : AnalyticFamily R)

abbrev comparison (n : ℕ) : onStage E.sectionsLimit n ⟶ E.obj n :=
  onQuotient (E.project n)

theorem comparison_unit (n : ℕ) :
    toStage E.sectionsLimit n ≫
      (Modules.direct (thick (ideal R) n).ambient).map (E.comparison n) = E.project n :=
  onQuotient_unit (E.project n)

theorem comparison_natural (d : n ≤ m) :
    imageDown E.sectionsLimit d ≫
        (Modules.direct (thick (ideal R) n).ambient).map (E.comparison n) =
      (Modules.direct (thick (ideal R) m).ambient).map (E.comparison m) ≫ E.down d := by
  apply (cancel_epi (toStage E.sectionsLimit m)).mp
  rw [← Category.assoc,toStage_down,E.comparison_unit,← Category.assoc,E.comparison_unit]
  exact (Sequence.legs E.system d).symm

theorem project_quotient (h : IsFormal R) (a : QuotientSystem E.system) (n : ℕ) :
    QuotientMap n (E.project n) :=
  ⟨a.leg_epi h n,a.leg_zero h n⟩

/-- This includes the map from the quotient system and the canonical
isomorphisms on each analytic thickening. -/
def Recovered : Prop :=
  Coherent E.sectionsLimit ∧ (∀ n, IsIso (E.comparison n)) ∧
    ∃ e : reductions E.sectionsLimit ≅ E.system,
      ∀ n, projection E.sectionsLimit n ≫ e.hom.app (op n) = E.project n

theorem effective (h : IsFormal R) (k : ∀ n, Coherent (E.obj n)) (b : E.Changes) :
    E.Recovered := by
  have a := E.quotient h k b
  exact ⟨a.coherent_limit h,fun n => iso_of_quotient _ (E.project_quotient h a n),
    (a.effective h).2⟩

end AnalyticFamily

end FormalModules

end ANNS.ChapterIV.SteinLimit
