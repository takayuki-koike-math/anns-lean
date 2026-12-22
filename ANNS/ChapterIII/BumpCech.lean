module

public import ANNS.ChapterIII.BumpLeray

/-! # ANNS III.2.160 and 175. Finiteness for the kernel-quotient topology of a finite Leray covering -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set
open ANNS.ChapterIII.SectionTopology
attribute [local instance] has_ext
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {U V W T : Opens X} {n : ℕ} {ι κ : Type}
open Oka.Grauert.AnalyticSpace Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying
open ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
open scoped ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Transfer

variable (P : SteinCover X.A U W)
namespace SteinCover

def refinement : Refinement (X := TopCat.of X) P.big P.small :=
  ⟨id,fun i _ hx => P.inside i (subset_closure hx)⟩

theorem onto_ambient (m : Oka.AnalyticSheaf.Coherent X.R M) (w : Bumped X.A U W)
    {q : ℕ} (hq : 0 < q) :
    Function.Surjective (restrictCoh (underlying (X := X) M)
      ((union_le P.refinement).trans P.within) q) := by
  have r : ∀ (D : Opens X) (_ : D = U) (e : D ≤ W),
      Function.Surjective (restrictCoh (underlying (X := X) M) e q) := by
    rintro _ rfl _
    exact w.surjective m hq
  exact r _ P.covers _

theorem onto (m : Oka.AnalyticSheaf.Coherent X.R M) (w : Bumped X.A U W)
    {q : ℕ} (hq : 0 < q) :
    Function.Surjective (onH (underlying (X := X) M).obj P.refinement q) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ : ParacompactSpace (TopCat.of ((iSup P.big : Opens X) : Set X)) :=
    inferInstanceAs (ParacompactSpace ↥(iSup P.big : Opens X))
  let _ : ParacompactSpace (TopCat.of ((iSup P.small : Opens X) : Set X)) :=
    inferInstanceAs (ParacompactSpace ↥(iSup P.small : Opens X))
  exact onto_refinement P.refinement (on_union m P.outer) (on_union m P.inner)
    P.within (P.onto_ambient m w hq)

theorem finite_quotient (M : SheafOfModules.{0} X.R) [Cech.Models (X := X) M] (w : Bumped X.A U W)
    {q : ℕ} (hq : 0 < q) :
    FiniteDimensional ℂ (Cech.Classes (X := X) M P.small q) ∧
    T2Space (Cech.Classes (X := X) M P.small q) ∧
      Cech.closedBoundaries (X := X) M P.small q :=
  Cech.shrinking (X := X) M P.refinement ⟨P.compact,P.inside⟩ q
    (P.onto (M := M) Cech.Models.coherent w hq)

end SteinCover

end ANNS.ChapterIII.Bumping
