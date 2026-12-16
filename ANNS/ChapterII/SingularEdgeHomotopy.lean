module

public import ANNS.ChapterII.SingularEdgeGlobal
public import ANNS.ChapterI.IntegralChainCohomologyHomotopy
public import ANNS.ChapterI.IntegralSimplicialCohomologyFunctor
public import ANNS.ChapterI.IntegralSimplicialUniversalCoefficients
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # ANNS II.3.81. Chain homotopies and positive-degree local primitives, without divisibility of the coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}


open Integral.SimplicialCochains
open Integral.ChainCohomology
open SmallSingular

theorem dual_pull {A B : SSet.{u}} (f : A ⟶ B) (z : Cohomology B G m) :
    (functionCohomologyEquiv A G m).symm (cohomologyPullback G f m z) =
      dualCohomologyMap G (SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))) m
        ((functionCohomologyEquiv B G m).symm z) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact functionEquiv_symm_pullback G f m a.val

theorem singular_homotopy {f g : Y ⟶ X} (H : TopCat.Homotopy f g)
    (z : Cohomology (singular X) G m) :
    cohomologyPullback G (TopCat.toSSet.map f) m z =
      cohomologyPullback G (TopCat.toSSet.map g) m z := by
  apply (functionCohomologyEquiv (singular Y) G m).symm.injective
  rw [dual_pull,dual_pull]
  exact dualCohomologyMap_homotopy G
    (TopCat.Homotopy.singularChainComplexFunctorObjMap H (ModuleCat.of ℤ (ULift.{u} ℤ))) m _

theorem ordinaryPull_homotopy {f g : Y ⟶ X} (H : TopCat.Homotopy f g)
    (z : AlgebraicTopology.SingularCohomology X G m) :
    ordinaryPull f G m z = ordinaryPull g G m z := by
  simp only [ordinaryPull, LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [singular_homotopy H]

theorem null_positive {f : Y ⟶ X} (hf : f.hom.Nullhomotopic)
    (z : Cohomology (singular X) G (m+1)) :
    cohomologyPullback G (TopCat.toSSet.map f) (m+1) z = 0 := by
  obtain ⟨x,⟨H⟩⟩ := hf
  let P := TopCat.of PUnit.{u+1}
  let a : Y ⟶ P := TopCat.ofHom (ContinuousMap.const Y PUnit.unit)
  let b : P ⟶ X := TopCat.ofHom (ContinuousMap.const P x)
  have e : TopCat.Homotopy f (a ≫ b) := H
  have hh : Subsingleton (Cohomology (singular P) G (m+1)) :=
    Integral.AlgebraicTopology.point_positive G m
  have hz : cohomologyPullback G (TopCat.toSSet.map b) (m+1) z = 0 := Subsingleton.elim _ _
  rw [singular_homotopy e, TopCat.toSSet.map_comp,cohomologyPullback_comp,hz,map_zero]

theorem null_primitive {f : Y ⟶ X} (hf : f.hom.Nullhomotopic)
    (a : Integral.SimplicialCochains.Cochain (singular X) G (m+1))
    (ha : Integral.SimplicialCochains.differential (singular X) G (m+1) a = 0) :
    ∃ b, Integral.SimplicialCochains.differential (singular Y) G m b =
      pullback G (TopCat.toSSet.map f) (m+1) a := by
  let z : SC (G := G) (singular X) (m+1) := ⟨a,ha⟩
  have h := null_positive hf (scClass G _ _ z)
  rw [pull_class] at h
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  exact ⟨b, congrArg Subtype.val hb⟩

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
