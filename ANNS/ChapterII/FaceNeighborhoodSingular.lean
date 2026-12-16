module

public import ANNS.ChapterII.FaceNeighborhoodSubcomplex
public import ANNS.ChapterII.CechBaseSingular

/-! # ANNS II.3.117. Singular restriction and its inverse in all degrees. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood.StrongRetraction

open ANNS.SimplicialStars ANNS.AlgebraicTopology
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SingularEdge BaseMap
attribute [local instance] has_ext enough
universe u v
variable {X : Type u} [TopologicalSpace X] {Z V : Set X}
    (r : StrongRetraction Z V) (G : Type u) [AddCommGroup G] (q : ℕ)

abbrev i : TopCat.of Z ⟶ TopCat.of V := TopCat.ofHom (inclusion r.subset)
abbrev p : TopCat.of V ⟶ TopCat.of Z := TopCat.ofHom r.retract

theorem i_p : r.i ≫ r.p = 𝟙 (TopCat.of Z) :=
  congrArg TopCat.ofHom r.fixed

def p_i : TopCat.Homotopy (r.p ≫ r.i) (𝟙 (TopCat.of V)) := r.deformation.toHomotopy

def singular : SingularCohomology V G q ≃ₗ[ℤ] SingularCohomology Z G q where
  __ := ordinaryPull r.i G q
  invFun := ordinaryPull r.p G q
  left_inv x := by
    change ordinaryPull r.p G q (ordinaryPull r.i G q x) = x
    rw [← ordinaryPull_comp,ordinaryPull_homotopy r.p_i,ordinaryPull_id]
  right_inv x := by
    change ordinaryPull r.i G q (ordinaryPull r.p G q x) = x
    rw [← ordinaryPull_comp,i_p,ordinaryPull_id]

theorem singular_apply (x : SingularCohomology V G q) :
    r.singular G q x = ordinaryPull r.i G q x := rfl

theorem singular_symm_apply (x : SingularCohomology Z G q) :
    (r.singular G q).symm x = ordinaryPull r.p G q x := rfl

end ANNS.ChapterII.FaceNeighborhood.StrongRetraction
