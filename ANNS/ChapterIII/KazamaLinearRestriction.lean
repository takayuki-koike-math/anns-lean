module

public import ANNS.ChapterIII.BumpLinearDelta

/-! # ANNS III.2.200. Complex-linear transition maps on the restricted right derived groups -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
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

theorem restriction_smul (i : Q ≤ P) (z : ℂ) (x : atOpen (X:=X) M P n) :
    let _ := atOpenScalars (X:=X) M P n
    let _ := atOpenScalars (X:=X) M Q n
    restrictDerived (X:=X) M i n (z • x) = z • restrictDerived (X:=X) M i n x := by
  let _ := atOpenScalars (X:=X) M P n
  let _ := atOpenScalars (X:=X) M Q n
  obtain ⟨y,rfl⟩ := (toDerived (X:=X) M P n).surjective x
  let g := mult M (X.scalars z)
  have e : toDerived (X:=X) M P n (y.comp (Ext.mk₀ g) (add_zero n)) =
      z • toDerived (X:=X) M P n y := derived_mult (X:=X) (M:=M) z y
  have d : toDerived (X:=X) M Q n ((Along.restriction i y).comp (Ext.mk₀ g) (add_zero n)) =
      z • toDerived (X:=X) M Q n (Along.restriction i y) :=
    derived_mult (X:=X) (M:=M) z (Along.restriction i y)
  refine (congrArg (restrictDerived (X:=X) M i n) e.symm).trans ?_
  refine (restrict_toDerived (X:=X) (M:=M) i n _).trans ?_
  refine Eq.trans ?_ (congrArg (fun w => z • w)
    (restrict_toDerived (X:=X) (M:=M) i n y).symm)
  exact (congrArg (toDerived (X:=X) M Q n)
    (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (Along.change i)) y
      (Ext.mk₀ g) (zero_add n)).symm).trans d

def linearRestriction (M : SheafOfModules.{0} X.R) (i : Q ≤ P) (n : ℕ) :
    let _ := atOpenScalars (X:=X) M P n
    let _ := atOpenScalars (X:=X) M Q n
    atOpen (X:=X) M P n →ₗ[ℂ] atOpen (X:=X) M Q n := by
  let _ := atOpenScalars (X:=X) M P n
  let _ := atOpenScalars (X:=X) M Q n
  exact { restrictDerived (X:=X) M i n with
    map_smul' := fun z x => restriction_smul (X:=X) (M:=M) i z x }

theorem restriction_refl (x : atOpen (X:=X) M P n) :
    restrictDerived (X:=X) M (le_refl P) n x = x := by
  obtain ⟨y,rfl⟩ := (toDerived (X:=X) M P n).surjective x
  rw [restrict_toDerived]
  let F := underlying (X:=X) M
  have h : restrictCoh F (le_refl P) n = 𝟙 _ := (F.cohomologyPresheaf n).map_id (op P)
  exact congrArg (toDerived (X:=X) M P n)
    (congrArg (fun g : Sheaf.H'.{0} F n P ⟶ Sheaf.H'.{0} F n P => g y) h)

end ANNS.ChapterIII.Kazama.Suspension

