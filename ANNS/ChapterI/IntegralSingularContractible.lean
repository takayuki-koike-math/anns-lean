module

public import ANNS.ChapterI.SimplicialArbitraryCoefficients
public import ANNS.ChapterI.SingularCohomology

/-! # Actual singular cohomology of a contractible space with arbitrary abelian coefficients

The point complex has an explicit primitive from its alternating sum.
An actual homotopy equivalence to the point then transports this fact.
No injective or divisible coefficient hypothesis is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory ContinuousMap
open scoped Simplicial BigOperators

namespace ANNS.Integral.AlgebraicTopology
open ANNS.Integral.SimplicialCochains ANNS.Integral.NonnegativeCohomology

universe u v
variable (X : Type u) [TopologicalSpace X]
variable (F : Type v) [AddCommGroup F]

def singularFunctionCohomologyEquiv (n : ℕ) :
    Cohomology (TopCat.toSSet.obj (TopCat.of X)) F n ≃ₗ[ℤ]
      ANNS.AlgebraicTopology.SingularCohomology X F n :=
  ordinaryCohomologyEquiv (TopCat.toSSet.obj (TopCat.of X)) F n

theorem point_primitive (n : ℕ)
    (c : Cochain (TopCat.toSSet.obj (TopCat.of PUnit.{u+1})) F (n+1))
    (hc : differential (TopCat.toSSet.obj (TopCat.of PUnit.{u+1})) F (n+1) c=0) :
    ∃ b,differential (TopCat.toSSet.obj (TopCat.of PUnit.{u+1})) F n b=c := by
  let X := TopCat.toSSet.obj (TopCat.of PUnit.{u+1})
  let s (k : ℕ) : X _⦋k⦌ := Classical.choice inferInstance
  let z := c (s (n+1))
  have hzval (a : X _⦋n+1⦌) : c a=z := congrArg c (by
    apply ULift.ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fun _ ↦ Subsingleton.elim _ _))
  have hz := congrFun hc (s (n+2))
  rw [differential_apply,Fin.sum_univ_succ] at hz
  simp only [hzval,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,
    mul_smul,neg_one_smul,smul_neg,Finset.sum_neg_distrib] at hz
  refine ⟨fun _ ↦ z,?_⟩
  funext a
  rw [differential_apply,hzval]
  have hz' : z-(∑ i : Fin (n+2),(-1 : ℤ)^i.val • z)=0 := by
    simpa only [Pi.zero_apply,sub_eq_add_neg] using hz
  exact (sub_eq_zero.mp hz').symm

theorem point_positive (n : ℕ) :
    Subsingleton (Cohomology (TopCat.toSSet.obj (TopCat.of PUnit.{u+1})) F (n+1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨b,hb⟩ := point_primitive F n a.val a.property
  exact ⟨b,Subtype.ext hb⟩

theorem singularFunctionCohomology_positive [ContractibleSpace X] (n : ℕ) (hn : n≠0) :
    Subsingleton (Cohomology (TopCat.toSSet.obj (TopCat.of X)) F n) := by
  let e : X ≃ₕ PUnit.{u+1} := (ContractibleSpace.hequiv X PUnit.{u+1}).some
  let f := TopCat.toSSet.map (TopCat.ofHom e.toFun)
  have hf (k : ℕ) : Function.Bijective
      (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) k).hom :=
    (ANNS.AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv e
      (ModuleCat.of ℤ (ULift.{u} ℤ)) k).toLinearEquiv.bijective
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let : Subsingleton (Cohomology (TopCat.toSSet.obj (TopCat.of PUnit.{u+1})) F (k+1)) :=
    point_positive F k
  exact (arbitraryCoefficientEquiv F f hf (k+1)).symm.injective.subsingleton

end ANNS.Integral.AlgebraicTopology
