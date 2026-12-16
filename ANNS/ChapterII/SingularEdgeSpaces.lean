module

public import ANNS.ChapterII.SingularEdgeInjective
public import ANNS.ChapterII.SingularEdgeFunctor
public import ANNS.ChapterI.UCTNatural

/-! # ANNS II.3.81. Locally contractible paracompact Hausdorff spaces. Naturality and homotopy invariance. -/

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


theorem ordinaryPull_eq_singularPullback {X Y : TopCat.{0}} (f : Y ⟶ X)
    (G : Type) [AddCommGroup G] (m : ℕ) :
    ordinaryPull f G m = AlgebraicTopology.singularPullback G f.hom m := rfl

theorem ordinaryPull_coeff (φ : F →ₗ[ℤ] G) (f : Y ⟶ X)
    (z : AlgebraicTopology.SingularCohomology X F m) :
    ordinaryPull f G m (Integral.SimplicialCochains.ordinaryCoefficientMap
        (SmallSingular.singular X) φ m z) =
      Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular Y) φ m
        (ordinaryPull f F m z) := by
  simp only [ordinaryPull,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [Integral.SimplicialCochains.ordinaryCohomologyEquiv_symm_coefficient,
    ← Integral.SimplicialCochains.ordinaryCohomologyEquiv_coefficient]
  exact congrArg _ (Integral.SimplicialCochains.coefficientCohomology_pullback _ _ _ _ _).symm

variable [T2Space X] [ParacompactSpace X] (hX : LocallyContractibleSpace X)

def sheaf (G : Type u) [AddCommGroup G] (m : ℕ) :
    Hs (GX X G) m ≃+ AlgebraicTopology.SingularCohomology X G m :=
  (proposition_3_81_global X G m).symm.trans (locallyContractible hX G m)

theorem sheaf_global (z : Global (GX X G) m) :
    sheaf hX G m (globalMap (GX X G) m z) = comparison X G m z :=
  congrArg (locallyContractible hX G m) ((proposition_3_81_global X G m).symm_apply_apply z)

theorem sheaf_kappa (hu : iSup U = ⊤) (z : Hc (GX X G) U m) :
    sheaf hX G m (kappa (GX X G) m hu z) = toSingular hu G m z := by
  rw [← global_apply,sheaf_global,comparison_leg]

theorem sheaf_natural (φ : F →ₗ[ℤ] G) (z : Hs (GX X F) m) :
    sheaf hX G m (Sheaf.H.map (coefficient X φ) m z) =
      Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X) φ m
        (sheaf hX F m z) := by
  obtain ⟨x,rfl⟩ := (global_bijective (GX X F) m).2 z
  rw [← global_natural,sheaf_global,sheaf_global,coefficient_global]

include hX in
theorem good_isomorphism (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Bijective (kappa (GX X G) m hu) := by
  have he : ⇑(kappa (GX X G) m hu) =
      ⇑((proposition_3_81_good hu h G m).toAddEquiv.trans (sheaf hX G m).symm) := by
    funext z
    exact (sheaf hX G m).eq_symm_apply.mpr
      ((sheaf_kappa hX hu z).trans (toSingular_good hu h z))
  rw [he]
  exact AddEquiv.bijective _

include hX in
theorem contractible_positive [ContractibleSpace X] (G : Type u) [AddCommGroup G]
    (hm : m ≠ 0) : Subsingleton (Hs (GX X G) m) := by
  have : Subsingleton (Integral.SimplicialCochains.Cohomology (SmallSingular.singular X) G m) :=
    Integral.AlgebraicTopology.singularFunctionCohomology_positive X G m hm
  have : Subsingleton (AlgebraicTopology.SingularCohomology X G m) :=
    (Integral.SimplicialCochains.ordinaryCohomologyEquiv (SmallSingular.singular X) G m).symm.injective.subsingleton
  exact (sheaf hX G m).injective.subsingleton

variable [T2Space Y] [ParacompactSpace Y] (hY : LocallyContractibleSpace Y)

theorem natural_space (f : Y ⟶ X) (x : Global (GX X G) m) :
    locallyContractible hY G m (globalPull f G m x) =
      ordinaryPull f G m (locallyContractible hX G m x) :=
  natural f x

omit [T2Space X] [ParacompactSpace X] in
include hY in
theorem homotopy {f g : Y ⟶ X} (H : TopCat.Homotopy f g) (x : Global (GX X G) m) :
    globalPull f G m x = globalPull g G m x := by
  apply comparison_injective hY
  rw [natural,natural,ordinaryPull_homotopy H]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
