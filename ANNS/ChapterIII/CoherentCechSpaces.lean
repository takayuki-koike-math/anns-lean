module

public import ANNS.ChapterIII.CoherentSectionTopology
public import ANNS.ChapterII.CechCalculus
public import ANNS.ChapterI.CompactCohomologyDiagram

/-! # III.2.173. The complex Fréchet spaces on the actual ordered Čech cochains of Chapter II -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}

/-- Choose the III.2.166 topology by its canonical construction. -/
class Models (M : SheafOfModules.{0} X.R) : Prop where
  coherent : Oka.AnalyticSheaf.Coherent X.R M

variable [Models M]

abbrev structures (M : SheafOfModules.{0} X.R) [Models M] : System M :=
  system (Models.coherent (M := M))

scoped instance secMetric (M : SheafOfModules.{0} X.R) [Models M] (D : Opens X) :
    MetricSpace (Sec M D) := (structures M).metric D

scoped instance secGroup (D : Opens X) : IsUniformAddGroup (Sec M D) :=
  ((structures M).properties D).1

scoped instance secComplete (D : Opens X) : CompleteSpace (Sec M D) :=
  ((structures M).properties D).2.1

scoped instance secReal (D : Opens X) : ContinuousSMul ℝ (Sec M D) :=
  ((structures M).properties D).2.2.2.1

scoped instance secScalar (D : Opens X) : ContinuousSMul ℂ (Sec M D) :=
  ((structures M).properties D).2.2.2.2.1

scoped instance secPoly (D : Opens X) : PolynormableSpace ℂ (Sec M D) :=
  ((structures M).properties D).2.2.2.2.2.2

abbrev ab (M : SheafOfModules.{0} X.R) : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  (SheafOfModules.toSheaf X.R).obj M

abbrev patch (U : ι → Opens X) {q : ℕ} (t : Fin (q+1) → ι) : Opens X :=
  meet (X := TopCat.of X) U t

/-- All ordered tuples, including repetitions and empty intersections. -/
abbrev Cochains (M : SheafOfModules.{0} X.R) (U : ι → Opens X) (q : ℕ) :=
  ∀ t : Fin (q+1) → ι, Sec M (patch U t)

abbrev Refines (U : ι → Opens X) (V : κ → Opens X) :=
  Refinement (X := TopCat.of X) U V

theorem cochains_frechet [Finite ι] (U : ι → Opens X) (q : ℕ) :
    IsUniformAddGroup (Cochains M U q) ∧ CompleteSpace (Cochains M U q) ∧
      FirstCountableTopology (Cochains M U q) ∧ T2Space (Cochains M U q) ∧
      ContinuousSMul ℂ (Cochains M U q) ∧ PolynormableSpace ℂ (Cochains M U q) := by
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

end ANNS.ChapterIII.SectionTopology.Cech

