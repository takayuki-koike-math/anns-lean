module

public import ANNS.ChapterIII.OhsawaDualConvergence
public import ANNS.ChapterI.TestFunctionLF
public import ANNS.ChapterI.OpenCompactCover

/-! # ANNS III.2.196. The countable support stages of a test function space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2010000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
open ANNS.SmoothFunctions ANNS.TestFunctions
open scoped Distributions ContDiff
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable (Ω : Opens Z)

theorem stages_mono : Monotone (openCompactCover Ω.isOpen).sets := by
  let _ : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  intro i j h
  exact image_mono ((CompactExhaustion.choice Ω).subset h)

theorem test_on_stage (f : TestFunctions.Space Ω) :
    ∃ i, ∃ z, stageInclusion Ω (openCompactCover Ω.isOpen) i z = f := by
  obtain ⟨i,b⟩ := (openCompactCover Ω.isOpen).compact_subset_stage
    (openCompactCover_locally Ω.isOpen) (stages_mono Ω) f.hasCompactSupport f.tsupport_subset
  refine ⟨i,⟨f,f.contDiff,fun _ hx => image_eq_zero_of_notMem_tsupport
    (fun h => hx (b h))⟩,?_⟩
  exact TestFunction.ext (fun _ => rfl)

theorem stage_bounds :
    CountableControl (fun x y : ℕ → StrongDual ℂ (TestFunctions.Space Ω) =>
      ∀ i, UnitBounds (fun f : StrongDual ℂ (TestFunctions.Space Ω) =>
        f.comp (stageInclusion Ω (openCompactCover Ω.isOpen) i)) x y) := by
  apply control_all
  intro i
  have := (SmoothSupported.frechet (compactStage Ω (openCompactCover Ω.isOpen) i)).2.2.2
  apply control_units

end ANNS.ChapterIII.Ohsawa.ClosedRange

