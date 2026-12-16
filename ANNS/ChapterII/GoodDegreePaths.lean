module

public import ANNS.ChapterII.GoodDegreeComparison
public import ANNS.ChapterI.HurewiczChains
public import Mathlib.Topology.Subpath

/-! # ANNS II.3.85. Evaluation of a singular cocycle along subpaths -/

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

abbrev SingularCycles (X : TopCat.{u}) (G : Type u) [AddCommGroup G] :=
  ANNS.Integral.NonnegativeCohomology.cycles (ANNS.Integral.SimplicialCochains.differential (singular X) G) 1

def singularClass (c : SingularCycles X G) : ANNS.AlgebraicTopology.SingularCohomology X G 1 :=
  ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1 (Submodule.Quotient.mk c)

variable (c : SingularCycles X G)

def reduced : Hurewicz.Reduced X →ₗ[ℤ] G :=
  (Hurewicz.d X 1).range.liftQ
    ((ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 1).symm c.val) (by
      have h : ANNS.Integral.SimplicialCochains.integralDifferential (singular X) G 1
          ((ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 1).symm c.val) = 0 := by
        apply (ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 2).injective
        rw [ANNS.Integral.SimplicialCochains.functionEquiv_differential,LinearEquiv.apply_symm_apply,map_zero]
        exact c.property
      rintro _ ⟨y,rfl⟩
      exact LinearMap.congr_fun h y)

theorem reduced_path {x y : X} (p : Path x y) :
    reduced c (Hurewicz.edge p) = c.val (pathSimplex p) :=
  ANNS.Integral.SimplicialCochains.functionEquiv_symm_generator (singular X) G 1 c.val (pathSimplex p)

theorem sum_subpath {x y : X} (p : Path x y) (s t r : I) :
    c.val (pathSimplex (p.subpath s r)) =
      c.val (pathSimplex (p.subpath s t)) + c.val (pathSimplex (p.subpath t r)) := by
  rw [← reduced_path,← reduced_path,← reduced_path,
    ← Hurewicz.edge_homotopic (Path.Homotopic.subpath_trans_subpath p s t r),
    Hurewicz.edge_trans,map_add]

theorem pathSimplex_in {x y : X} (p : Path x y) {W : Set X} (hp : Set.range p ⊆ W) :
    pathSimplex p ∈ (inSubset X W).obj _ := by
  apply (mem_inSubset_iff _ _ _ _).mpr
  intro z
  exact hp ⟨_,rfl⟩

theorem pathSimplex_target {x y : X} (p : Path x y) :
    (singular X).δ 0 (pathSimplex p) = TopCat.toSSetObj₀Equiv.symm y := by
  simp [singular,pathSimplex,TopCat.pathEquiv,TopCat.I.homeomorph]
  exact p.target

theorem pathSimplex_source {x y : X} (p : Path x y) :
    (singular X).δ 1 (pathSimplex p) = TopCat.toSSetObj₀Equiv.symm x := by
  simp [singular,pathSimplex,TopCat.pathEquiv,TopCat.I.homeomorph]
  exact p.source

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
