module

public import ANNS.ChapterII.TopologicalComparisonSheaf
public import ANNS.ChapterII.CechGlobalComparison
public import ANNS.ChapterI.IntegralSingularContractible

/-! # ANNS II.3.81. Global comparison and acyclicity on contractible spaces

Cofinality of good covers, when available on a contractible space,
proves acyclicity without the Leray hypothesis. This computes H on
the space itself. Identifying H' on an ambient open with H on its
subspace is a separate problem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext

def GoodRefinements (X : TopCat.{u}) : Prop :=
  ∀ D : Cover X, ∃ (κ : Type u) (V : κ → Opens X),
    iSup V = ⊤ ∧ Good V ∧ Nonempty (Refinement D.family V)

theorem good_positive [ContractibleSpace X] (hu : iSup U = ⊤) (h : Good U)
    (G : Type u) [AddCommGroup G] (hn : n ≠ 0) : Subsingleton (Hc (GX X G) U n) := by
  have := ANNS.Integral.AlgebraicTopology.singularFunctionCohomology_positive X G n hn
  let e := ANNS.Integral.AlgebraicTopology.singularFunctionCohomologyEquiv X G n
  exact ((proposition_3_81_good hu h G n).trans e.symm).injective.subsingleton

theorem global_positive [ContractibleSpace X] (hr : GoodRefinements X)
    (G : Type u) [AddCommGroup G] (hn : n ≠ 0) : Subsingleton (Global (GX X G) n) := by
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨D,x,rfl⟩ := global_rep (GX X G) n z
  obtain ⟨κ,V,hv,h,⟨r⟩⟩ := hr D
  have := good_positive hv h G hn
  exact colimit_zero (GX X G) n D.total hv r x (Subsingleton.elim _ _)

variable [T2Space X] [ParacompactSpace X]

theorem sheaf_positive [ContractibleSpace X] (hr : GoodRefinements X)
    (G : Type u) [AddCommGroup G] (hn : n ≠ 0) : Subsingleton (Hs (GX X G) n) := by
  have := global_positive hr G hn
  exact (global_bijective (GX X G) n).2.subsingleton

def proposition_3_81_global (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (G : Type u) [AddCommGroup G] (n : ℕ) :
    Global (GX X G) n ≃+ Hs (GX X G) n :=
  AddEquiv.ofBijective (globalMap (GX X G) n).hom (global_bijective _ n)

def globalToSingular (h : Good U) (hl : Leray (GX X G) U) (n : ℕ) :
    Global (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  (proposition_3_81_global X G n).trans (sheafToSingular h hl n)

theorem globalToSingular_leg (h : Good U) (hl : Leray (GX X G) U)
    (x : Hc (GX X G) U n) :
    globalToSingular h hl n (leg (GX X G).obj n hl.1 x) =
      proposition_3_81_good hl.1 h G n x :=
  (congrArg (sheafToSingular h hl n) (global_apply (GX X G) n hl.1 x)).trans
    (sheafToSingular_kappa h hl x)

end ANNS.ChapterII.OrderedCech.TopologicalComparison
