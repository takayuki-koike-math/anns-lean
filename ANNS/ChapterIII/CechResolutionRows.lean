module

public import ANNS.ChapterII.LocalDRCycle
public import ANNS.ChapterII.OpenRegularSmooth
public import ANNS.ChapterIII.CoherentOpenAcyclic
public import ANNS.ChapterII.CechSignExistence

/-! # ANNS III.2.161, (218). Horizontal exactness on any open cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DolbeaultRows
open ANNS ANNS.ChapterII ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]


open OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
open SheafModules.CompactMV.Intrinsic (onOpen)
variable (D : Diagram E X) {ι : Type} {O : ι → Opens X}

theorem patch_acyclic (W : Opens X) (i n : ℕ) :
    Subsingleton (Sheaf.H'.{0} (CechSign.ab (D.K.X i)) (n+1) W) := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let _ : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let M := D.K.X i
  have h : definition_3_48 (SheafOfModules.evaluation (Coeff X) (op W)) M :=
    OpenRestriction.smooth_acyclic W 𝓘(ℝ,E) (Coeff X) (D.w i).smoothSheaf
      (localToSmooth 𝓘(ℝ,E) X ⊤)
  apply SectionTopology.TraceOpen.subsingleton W _ (n+1)
  exact Underlying.acyclic ((onOpen (Coeff X) W).obj M)
    ((OpenRestriction.acyclic_iff W (Coeff X) M).mp h) n

theorem leray (hu : iSup O = ⊤) (i : ℕ) : Leray (CechSign.ab (D.K.X i)) O := by
  refine ⟨hu,?_⟩
  intro m t _ q h
  cases q with
  | zero => omega
  | succ n => exact patch_acyclic D _ i n

theorem rows_exact (hu : iSup O = ⊤) : CechSign.RowsExact D.K O := by
  intro i n
  have := Underlying.acyclic (D.K.X i)
    (OpenRestriction.smooth_acyclic ⊤ 𝓘(ℝ,E) (Coeff X) (D.w i).smoothSheaf
      (localToSmooth 𝓘(ℝ,E) X ⊤)) n
  exact (leray_bijective (leray D hu i) (n+1)).1.subsingleton

end ANNS.ChapterIII.DolbeaultRows
