module

public import ANNS.ChapterIII.BumpLinear

/-! # ANNS III.2.160 and III.2.175. Finite-dimensionality on a bumped open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1420000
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

theorem SteinCover.finite_derived (P : SteinCover X.A U W) (M : SheafOfModules.{0} X.R)
    [Cech.Models (X := X) M] (w : Bumped X.A U W) {q : ℕ} (hq : 0 < q) :
    let _ := atOpenScalars (X := X) M U q
    FiniteDimensional ℂ (atOpen (X := X) M U q) := by
  rw [← P.covers]
  let _ := atOpenScalars (X := X) M (iSup P.small) q
  have f : FiniteDimensional ℂ (Cech.Classes (X := X) M P.small q) :=
    (P.finite_quotient (X := X) M w hq).1
  exact Module.Finite.equiv (compareLinear (X := X) (M := M)
    (on_union Cech.Models.coherent P.inner) q)

abbrev atOpenTopology (M : SheafOfModules.{0} X.R) (U : Opens X) (q : ℕ) :
    TopologicalSpace (atOpen (X := X) M U q) :=
  let _ := atOpenScalars (X := X) M U q
  moduleTopology ℂ (atOpen (X := X) M U q)

theorem finite (M : SheafOfModules.{0} X.R) [Cech.Models (X := X) M]
    (l : LocallyStein X.A U) (k : IsCompact (closure (U : Set X)))
    (i : closure (U : Set X) ⊆ W) (w : Bumped X.A U W) {q : ℕ} (hq : 0 < q) :
    let _ := atOpenScalars (X := X) M U q
    let _ := atOpenTopology (X := X) M U q
    FiniteDimensional ℂ (atOpen (X := X) M U q) ∧ T2Space (atOpen (X := X) M U q) := by
  let _ := atOpenScalars (X := X) M U q
  obtain ⟨P⟩ := stein_cover X.atlas l k i
  have d := P.finite_derived (X := X) M w hq
  exact ⟨d,module_hausdorff _⟩

end ANNS.ChapterIII.Bumping
