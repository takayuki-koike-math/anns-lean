module

public import ANNS.ChapterII.SingularEdgeSpaces

/-! # ANNS II.3.81. The canonical comparison out of Ext on a paracompact Hausdorff space. -/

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


variable [T2Space X] [ParacompactSpace X]

def sheafMap (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] (G : Type u) [AddCommGroup G]
    (m : ℕ) : Hs (GX X G) m →+ AlgebraicTopology.SingularCohomology X G m :=
  (comparison X G m).comp (proposition_3_81_global X G m).symm.toAddMonoidHom

theorem sheafMap_global (z : Global (GX X G) m) :
    sheafMap X G m (globalMap (GX X G) m z) = comparison X G m z :=
  congrArg (comparison X G m) ((proposition_3_81_global X G m).symm_apply_apply z)

theorem sheafMap_kappa (hu : iSup U = ⊤) (z : Hc (GX X G) U m) :
    sheafMap X G m (kappa (GX X G) m hu z) = toSingular hu G m z := by
  rw [← global_apply,sheafMap_global,comparison_leg]

theorem sheafMap_natural (φ : F →ₗ[ℤ] G) (z : Hs (GX X F) m) :
    sheafMap X G m (Sheaf.H.map (coefficient X φ) m z) =
      Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X) φ m
        (sheafMap X F m z) := by
  obtain ⟨x,rfl⟩ := (global_bijective (GX X F) m).2 z
  rw [← global_natural,sheafMap_global,sheafMap_global,coefficient_global]

theorem sheafMap_good (hu : iSup U = ⊤) (h : Good U)
    (z : AlgebraicTopology.SingularCohomology X G m) :
    sheafMap X G m (singularToSheaf hu h G m z) = z := by
  exact (sheafMap_kappa hu (singularToCech hu h G m z)).trans
    ((toSingular_good hu h _).trans ((singularToCech hu h G m).symm_apply_apply z))

theorem sheafMap_tri (T : SimplicialStars.Triangulation X ι) (z : Hs (GX X G) m) :
    sheafMap X G m z = proposition_3_81_sheaf T G m z := by
  obtain ⟨x,rfl⟩ := (global_bijective (GX X G) m).2 z
  exact (sheafMap_global x).trans (triangulated T G m x).symm

theorem sheafMap_bijective (hX : LocallyContractibleSpace X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Bijective (sheafMap X G m) := (sheaf hX G m).bijective

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
