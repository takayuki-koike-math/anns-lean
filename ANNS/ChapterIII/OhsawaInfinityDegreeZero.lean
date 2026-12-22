module

public import ANNS.ChapterII.InfinityCriteria
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # ANNS III.2.192. Lifting an actual degree zero cocycle by II.3.72. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6100
open ANNS ANNS.ChapterII ANNS.ChapterII.LocalDeRham
open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [T2Space X] [SigmaCompactSpace X]
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
open CompactSequence (outside reverse)

include k in
theorem lift_zero (h : Subsingleton (D.CompactCohomology 1)) (C : Compacts X)
    (v : D.OpenCycles (outside C) 0) :
    ∃ (L : Compacts X) (i : C ⟶ L) (s : D.OpenCycles ⊤ 0),
      D.restrictOpen (le_top : outside L ≤ ⊤) 0 s.val =
        D.restrictOpen (reverse i) 0 v.val := by
  obtain ⟨L,i,y,e⟩ := (D.extend_iff k C 0 (D.openClass (outside C) 0 v)).mp
    (h.elim _ _)
  obtain ⟨s,rfl⟩ := D.openClass_surjective ⊤ 0 y
  rw [D.openRestrict_class,D.openRestrict_class] at e
  have r : D.resCycle (le_top : outside L ≤ ⊤) 0 s = D.resCycle (reverse i) 0 v :=
    congrArg (NonnegativeCohomology.zeroEquiv _ (D.squareOpen (outside L))) e
  exact ⟨L,i,s,congrArg Subtype.val r⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
