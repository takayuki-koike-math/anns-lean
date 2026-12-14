module

public import ANNS.ChapterI.IntegralSimplicialCochainIso
public import ANNS.ChapterI.IntegralSingularContractible

/-! # Actual primitives from vanishing of the actual simplicial quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F]

theorem primitive_of_subsingleton (n : ℕ) [Subsingleton (Cohomology X F (n+1))]
    (c : Cochain X F (n+1)) (hc : differential X F (n+1) c=0) :
    ∃ b : Cochain X F n,differential X F n b=c := by
  let a : NonnegativeCohomology.cycles (differential X F) (n+1) := ⟨c,hc⟩
  have ha : NonnegativeCohomology.classOf (differential X F) (differential_square X F) (n+1) a=0 :=
    Subsingleton.elim _ _
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
  exact ⟨b,congrArg Subtype.val hb⟩

end ANNS.Integral.SimplicialCochains

namespace ANNS.Integral.AlgebraicTopology

universe u v
variable (X : Type u) [TopologicalSpace X] (F : Type v) [AddCommGroup F]

theorem singular_function_empty [IsEmpty X] (n : ℕ)
    (c : SimplicialCochains.Cochain (TopCat.toSSet.obj (TopCat.of X)) F n) : c=0 := by
  funext s
  let a : SimplexCategory.toTop.obj ⦋n⦌ := Classical.choice inferInstance
  exact isEmptyElim (s.down.hom a)

theorem singular_function_primitive [ContractibleSpace X] (n : ℕ)
    (c : SimplicialCochains.Cochain (TopCat.toSSet.obj (TopCat.of X)) F (n+1))
    (hc : SimplicialCochains.differential (TopCat.toSSet.obj (TopCat.of X)) F (n+1) c=0) :
    ∃ b,SimplicialCochains.differential (TopCat.toSSet.obj (TopCat.of X)) F n b=c := by
  let := singularFunctionCohomology_positive X F (n+1) (Nat.succ_ne_zero n)
  exact SimplicialCochains.primitive_of_subsingleton _ F n c hc

end ANNS.Integral.AlgebraicTopology
