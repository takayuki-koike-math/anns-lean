module

public import ANNS.ChapterII.PrimitiveGlobal
public import ANNS.ChapterII.GoodDegreeComparison
public import ANNS.ChapterII.GoodDegreeLoop
public import ANNS.ChapterI.SmoothSingularDeRhamComparison

/-! # ANNS II.3.84. Representing one ordinary cohomology class in the two coefficient conventions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext

variable {M : TopCat.{0}}

abbrev ComplexCycles (M : TopCat.{0}) :=
  NonnegativeCohomology.cycles (SimplicialCochains.differential (SmallSingular.singular M) ℂ) 1

def restrictCoefficients (z : ComplexCycles M) : SingularCycles M ℂ :=
  ⟨z.val, z.property⟩

def complexClass (z : ComplexCycles M) : AlgebraicTopology.SingularCohomology M ℂ 1 :=
  AlgebraicTopology.singularFunctionCohomologyEquiv M ℂ 1
    (NonnegativeCohomology.classOf _ (SimplicialCochains.differential_square
      (SmallSingular.singular M) ℂ) 1 z)

theorem singularClass_eq (z : ComplexCycles M) :
    singularClass (restrictCoefficients z) = complexClass z := by
  rfl

theorem exists_complex (x : AlgebraicTopology.SingularCohomology M ℂ 1) :
    ∃ z : ComplexCycles M, complexClass z = x := by
  obtain ⟨a,rfl⟩ := (AlgebraicTopology.singularFunctionCohomologyEquiv M ℂ 1).surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨z,rfl⟩

end ANNS.ChapterII.Primitive
