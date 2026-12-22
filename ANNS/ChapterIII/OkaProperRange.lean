module

public import ANNS.ChapterIII.AnalyticNilSupport
public import ANNS.ChapterIII.ProperDirectImage
public import ANNS.ChapterIII.OkaAnalyticSpace
public import Oka.TopDegreeTests

/-! # ANNS following III.2.171. The proper image as the support of the structure sheaf direct image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

/-- The set underlying the image, including for spaces with nilpotents. -/
theorem direct_structure_support (f : R ⟶ T) (h : IsComplexSpace R) (k : IsComplexSpace T)
    (p : IsProperMap f.val.base) :
    Oka.Grauert.moduleSupport ((Modules.direct (ThickModel.ringed f)).obj
      (SheafOfModules.unit (structureSheaf R))) = Set.range f.val.base :=
  Oka.Grauert.AnalyticSpace.TopDegree.direct_support (OkaSpace.holomorphic h k f) p

/-- Remmert's proper mapping theorem, using the support theorem and III.2.169. -/
theorem analytic_proper_range (f : R ⟶ T) (h : IsComplexSpace R) (k : IsComplexSpace T)
    (p : IsProperMap f.val.base) : AnalyticSubset T (Set.range f.val.base) := by
  rw [← direct_structure_support f h k p]
  exact SingularLocus.coherent_support k (coherent_direct f h k p h.coherent)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
