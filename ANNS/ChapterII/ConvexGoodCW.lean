module

public import ANNS.ChapterII.ConvexGoodComparison
public import ANNS.ChapterI.CWCech

/-! # II.3.81. Compatibility with the original CW zero-cell indexing in I.7.20

Use the original vertices directly. No replacement of the cover by a
different indexing family is needed for the agreement with I.7.24.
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

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open ANNS.SimplicialStars ANNS.SimplicialStars.Cells Topology Topology.RelCWComplex
open CategoryTheory.Abelian ANNS.Integral.SimplicialCochains ANNS.SmallSingular
attribute [local instance] has_ext

variable [CWComplex (Set.univ : Set X)] [T2Space X] (T : Cells.Structure X)

def cellStars : Nodes X → Opens X := fun i ↦ ⟨T.U i,T.isOpen_U i⟩

theorem cellStars_cover : iSup (cellStars T) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr (Set.mem_iUnion.mp (T.covers.symm ▸ Set.mem_univ x))

theorem cellStars_good : Good (cellStars T) := T.tuple_contractible

theorem cellStars_leray (G : Type u) [AddCommGroup G] :
    Leray (GX X G) (cellStars T) :=
  leray_of_triangulation T.triangulation G (cellStars_cover T) (cellStars_good T)

def proposition_3_81_cells (G : Type u) [AddCommGroup G] (n : ℕ) :
    Hc (GX X G) (cellStars T) n ≃ₗ[ℤ] ANNS.AlgebraicTopology.SingularCohomology X G n :=
  proposition_3_81_good (cellStars_cover T) (cellStars_good T) G n

theorem proposition_3_81_cells_agreement (x : ANNS.AlgebraicTopology.SingularCohomology X G n) :
    (proposition_3_81_cells T G n).symm x =
      toCech (cellStars T) G n (T.singularCechEquiv G n x) := rfl

def proposition_3_81_cw_sheaf (G : Type u) [AddCommGroup G] (n : ℕ) :
    Hs (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  sheafToSingular (cellStars_good T) (cellStars_leray T G) n

def proposition_3_81_cw (G : Type u) [AddCommGroup G] (n : ℕ) :
    Global (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  (proposition_3_81_cech T.triangulation G n).trans (proposition_3_81_cw_sheaf T G n)

theorem proposition_3_81_cw_leg (x : Hc (GX X G) (cellStars T) n) :
    proposition_3_81_cw T G n (leg (GX X G).obj n (cellStars_cover T) x) =
      proposition_3_81_cells T G n x := by
  change proposition_3_81_cw_sheaf T G n (globalMap (GX X G) n _) = _
  rw [global_apply]
  exact sheafToSingular_kappa (cellStars_good T) (cellStars_leray T G) x

theorem proposition_3_81_cw_agreement (x : ANNS.AlgebraicTopology.SingularCohomology X G n) :
    (proposition_3_81_cw T G n).symm x =
      leg (GX X G).obj n (cellStars_cover T)
        (toCech (cellStars T) G n (T.singularCechEquiv G n x)) := by
  apply (proposition_3_81_cw T G n).injective
  rw [AddEquiv.apply_symm_apply,proposition_3_81_cw_leg,← proposition_3_81_cells_agreement,
    LinearEquiv.apply_symm_apply]

theorem proposition_3_81_cw_natural (φ : F →ₗ[ℤ] G) (x : Global (GX X F) n) :
    proposition_3_81_cw T G n (globalCoeff (coefficient X φ) n x) =
      ordinaryCoefficientMap (singular X) φ n (proposition_3_81_cw T F n x) := by
  unfold proposition_3_81_cw proposition_3_81_cw_sheaf
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,proposition_3_81_cech_natural,
    sheafToSingular_natural]

end ANNS.ChapterII.OrderedCech.TopologicalComparison
