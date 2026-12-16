module

public import ANNS.ChapterII.SingularEdgeNatural
public import ANNS.ChapterII.SingularEdgeTriangulation
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS II.3.81. Simultaneous naturality in the space and coefficient group. -/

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


variable (φ : F →ₗ[ℤ] G)

open Integral.SimplicialCochains

theorem coefficient_total (hu : iSup U = ⊤) (z : AlgebraicTopology.SingularCohomology X F m) :
    toTotal hu G m (ordinaryCoefficientMap (SmallSingular.singular X) φ m z) =
    (coefficientHom (patches U) φ).totalMap m (toTotal hu F m z) := by
  simp only [toTotal,LinearEquiv.trans_apply,Integral.SmallSingular.ordinaryOpenCoverEquiv_apply,
    Integral.SmallSingular.ordinaryRestriction_coefficient]
  exact (unionTotalEquiv_coefficient (patches U) φ m
    (Integral.SmallSingular.ordinaryRestriction X (sets U) F m z)).symm

theorem coefficient_cover (hu : iSup U = ⊤) (a : Hc (GX X F) U m) :
    toSingular hu G m (hm U (coefficient X φ) m a) =
    ordinaryCoefficientMap (SmallSingular.singular X) φ m (toSingular hu F m a) := by
  apply (toTotal hu G m).injective
  rw [toTotal_toSingular,coefficient_total,toTotal_toSingular]
  obtain ⟨z,hz,rfl⟩ := cl_surj a
  rw [cl_cm,fromCover_cl,fromCover_cl]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact ((coefficientHom (patches U) φ).ambient_single m 0 (embed U F m z)).symm

theorem coefficient_global (x : Global (GX X F) m) :
    comparison X G m (globalCoeff (coefficient X φ) m x) =
    ordinaryCoefficientMap (SmallSingular.singular X) φ m (comparison X F m x) := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [globalCoeff_leg,comparison_leg,comparison_leg,coefficient_cover]

theorem pull_coefficient (f : Y ⟶ X) (x : Global (GX X F) m) :
    globalPull f G m (globalCoeff (coefficient X φ) m x) =
      globalCoeff (coefficient Y φ) m (globalPull f F m x) := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  have h := preimage_cover f D.total
  rw [globalCoeff_leg,globalPull_leg (baseChange f D.family) D.total h,
    globalPull_leg (baseChange f D.family) D.total h,globalCoeff_leg]
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  rw [cl_cm,Over.onCover_cl,Over.onCover_cl,cl_cm]
  rfl

open SimplicialStars
variable (T : Triangulation X ι) (S : Triangulation Y κ)

/-- Natural even for continuous maps not induced by simplicial maps. -/
theorem proposition_3_81_pull (f : Y ⟶ X) (x : Global (GX X G) m) :
    proposition_3_81 S G m (globalPull f G m x) = ordinaryPull f G m (proposition_3_81 T G m x) := by
  rw [triangulated S,triangulated T,natural]

theorem proposition_3_81_natural_both (f : Y ⟶ X) (x : Global (GX X F) m) :
    proposition_3_81 S G m (globalCoeff (coefficient Y φ) m (globalPull f F m x)) =
      ordinaryPull f G m (ordinaryCoefficientMap (SmallSingular.singular X) φ m
        (proposition_3_81 T F m x)) := by
  rw [← pull_coefficient,proposition_3_81_pull T S,proposition_3_81_natural]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
