module

public import ANNS.ChapterIII.KazamaMVMap
public import ANNS.ChapterIII.BumpLinearDelta

/-! # ANNS III.2.199. Restricting the obstruction for a sheaf of modules -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set Function
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open Oka.Grauert.AnalyticSpace Oka.Grauert.Serre
open ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.Coherence
open scoped ANNS.ChapterIII.SectionTopology
open Oka.Transfer CategoryTheory.Abelian
attribute [local instance] has_ext
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {P Q : Opens X} {n : ℕ}

open ANNS.ChapterII.Underlying
variable {B D G H : Opens X}

theorem obstruction_cut (M : SheafOfModules.{0} X.R) (i : B ≤ G) (j : D ≤ H)
    (s : Oka.Transfer.Sec M (G ⊓ H)) :
    let _ := atOpenScalars (X:=X) M (G ⊔ H) 1
    let _ := atOpenScalars (X:=X) M (B ⊔ D) 1
    restrictDerived (X:=X) M (sup_le_sup i j) 1 (obstructionLinear (X:=X) M G H s) =
      obstructionLinear (X:=X) M B D (rst M (inf_le_inf i j) s) := by
  let _ := atOpenScalars (X:=X) M (G ⊔ H) 1
  let _ := atOpenScalars (X:=X) M (B ⊔ D) 1
  let F := underlying (X:=X) M
  exact (restrict_toDerived (X:=X) (M:=M) (sup_le_sup i j) 1 (obstruction F G H s)).trans
    (congrArg (toDerived (X:=X) M (B ⊔ D) 1) (restrict_obstruction i j F s))

end ANNS.ChapterIII.Kazama.Suspension
