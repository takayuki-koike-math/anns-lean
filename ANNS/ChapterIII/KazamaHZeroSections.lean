module

public import ANNS.ChapterIII.KazamaMayerVietoris

/-! # ANNS III.2.199. Natural degree-zero comparison for the restricted module -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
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

def HZeroSections (M : SheafOfModules.{0} X.R) (P : Opens X) :
    let _ := atOpenScalars (X:=X) M P 0
    atOpen (X:=X) M P 0 ≃ₗ[ℂ] Oka.Transfer.Sec M P := by
  let _ := atOpenScalars (X:=X) M P 0
  let F := underlying (X:=X) M
  let t := toDerived (X:=X) M P 0
  let e := zeroth F P
  refine { t.symm.trans e with map_smul' := ?_ }
  intro z x
  obtain ⟨u,rfl⟩ := t.surjective x
  change e (t.symm (z • t u)) = z • (show Oka.Transfer.Sec M P from e (t.symm (t u)))
  have k : t (u.comp (Ext.mk₀ (mult M (X.scalars z))) (add_zero _)) =
      z • t u := derived_mult (X:=X) (M:=M) z u
  rw [← k,t.symm_apply_apply,t.symm_apply_apply]
  exact zeroth_map (mult M (X.scalars z)) u

theorem zero_comparison (x : ambient (underlying (X:=X) M) P 0) :
    let _ := atOpenScalars (X:=X) M P 0
    HZeroSections (X:=X) M P (toDerived (X:=X) M P 0 x) =
      zeroth (underlying (X:=X) M) P x :=
  congrArg (zeroth (underlying (X:=X) M) P) ((toDerived (X:=X) M P 0).symm_apply_apply x)

theorem zero_restrict (i : Q ≤ P) (x : atOpen (X:=X) M P 0) :
    let _ := atOpenScalars (X:=X) M P 0
    let _ := atOpenScalars (X:=X) M Q 0
    HZeroSections (X:=X) M Q (restrictDerived (X:=X) M i 0 x) =
      rst M i (HZeroSections (X:=X) M P x) := by
  let _ := atOpenScalars (X:=X) M P 0
  let _ := atOpenScalars (X:=X) M Q 0
  obtain ⟨y,rfl⟩ := (toDerived (X:=X) M P 0).surjective x
  rw [restrict_toDerived,zero_comparison,zero_comparison]
  exact zeroth_res i y

end ANNS.ChapterIII.Kazama.Suspension
