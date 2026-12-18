module

public import ANNS.ChapterIII.HarmonicObstruction
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterII.SingularOneSheaf
public import ANNS.ChapterI.SingularCohomologyLocal

/-! # ANNS III.2.78. Vanishing of singular H¹ suffices, without a triangulation, a good cover, or compactness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

open ANNS.AlgebraicTopology

def singularObstruction (A : Atlas X) : Globals A →+ SingularCohomology X ℂ 1 :=
  (DegreeOne.comparison X ℂ).comp (obstruction A)

theorem split_iff_singular (hf : A.PluriharmonicOn f univ) :
    A.SplitOn f univ ↔ singularObstruction A (sectionOf hf) = 0 := by
  let := A.locally_path_connected
  have hi := DegreeOne.comparison_injective (X := X) ℂ
  rw [split_iff_zero hf]
  exact ⟨fun h ↦ (congrArg (DegreeOne.comparison X ℂ) h).trans (map_zero _),
    fun h ↦ hi (h.trans (map_zero _).symm)⟩

theorem split_of_singular (hv : ∀ z : SingularCohomology X ℂ 1, z = 0)
    (hf : A.PluriharmonicOn f univ) : A.SplitOn f univ :=
  (split_iff_singular hf).mpr (hv _)

theorem exercise_2_78_vanishing (hv : ∀ z : SingularCohomology X ℂ 1, z = 0)
    {u : X → ℝ} (hu : A.PluriharmonicOn (fun x ↦ (u x : ℂ)) univ) : A.AsRealPart u univ :=
  (split_of_singular hv hu).real

theorem exercise_2_78_contractible [ContractibleSpace X]
    {u : X → ℝ} (hu : A.PluriharmonicOn (fun x ↦ (u x : ℂ)) univ) : A.AsRealPart u univ := by
  have := singularCohomology_positive_of_contractible X ℂ 1 one_ne_zero
  exact exercise_2_78_vanishing (fun _ ↦ Subsingleton.elim _ _) hu

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
