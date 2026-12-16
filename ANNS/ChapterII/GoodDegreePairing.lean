module

public import ANNS.ChapterII.GoodDegreeLoop

/-! # ANNS II.3.85. Evaluating ordinary singular cohomology on based loops -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

theorem representative (x : ANNS.AlgebraicTopology.SingularCohomology X G 1) :
    ∃ c : SingularCycles X G, singularClass c = x := by
  obtain ⟨z,rfl⟩ := (ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1).surjective x
  obtain ⟨c,rfl⟩ := (ANNS.Integral.NonnegativeCohomology.boundaries
    (ANNS.Integral.SimplicialCochains.differential (singular X) G)
    (ANNS.Integral.SimplicialCochains.differential_square (singular X) G) 1).mkQ_surjective z
  exact ⟨c,rfl⟩

variable {x : X} (γ : Path x x) (G : Type u) [AddCommGroup G]

def evalPath : SingularCycles X G →ₗ[ℤ] G where
  toFun c := c.val (pathSimplex γ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boundary_zero :
    ANNS.Integral.NonnegativeCohomology.boundaries (ANNS.Integral.SimplicialCochains.differential (singular X) G)
      (ANNS.Integral.SimplicialCochains.differential_square (singular X) G) 1 ≤ (evalPath γ G).ker := by
  rintro _ ⟨a,rfl⟩
  change ANNS.Integral.SimplicialCochains.differential (singular X) G 0 a (pathSimplex γ) = 0
  rw [ANNS.Integral.SimplicialCochains.differential_apply,Fin.sum_univ_two,pathSimplex_target,pathSimplex_source]
  simp

def loopValue : ANNS.AlgebraicTopology.SingularCohomology X G 1 →ₗ[ℤ] G :=
  (Submodule.liftQ _ (evalPath γ G) (boundary_zero γ G)).comp
    (ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1).symm.toLinearMap

theorem loopValue_class (c : SingularCycles X G) :
    loopValue γ G (singularClass c) = c.val (pathSimplex γ) := by
  let e := ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1
  change (Submodule.liftQ _ (evalPath γ G) (boundary_zero γ G))
    (e.symm (e (Submodule.Quotient.mk c))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
