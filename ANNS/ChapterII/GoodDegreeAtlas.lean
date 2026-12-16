module

public import ANNS.ChapterII.GoodDegreeClassification
public import ANNS.ChapterII.ConvexGoodComparison

/-! # II.3.85. The transition class under the all-degree comparison of II.3.81 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

namespace FlatClass
variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (h : c.IsFlat)


open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

variable {κ : Type} (T : Triangulation X κ)

theorem proposition_3_81_transition :
    proposition_3_81 T (Additive G) 1 (cech c h) =
      singularTransition c h (stars_cover T) (stars_good T) := by
  change proposition_3_81_sheaf T (Additive G) 1 (globalMap (sheaf X G) 1
    (leg _ _ (full c) _)) = _
  rw [global_apply]
  exact (congrArg (fun e : Hs (sheaf X G) 1 ≃+
    ANNS.AlgebraicTopology.SingularCohomology X (Additive G) 1 ↦
      e (kappa (sheaf X G) 1 (full c) (cl (edges c h) (FlatClass.closed c h))))
      (show proposition_3_81_sheaf T (Additive G) 1 =
        proposition_3_81_one (stars_cover T) (stars_good T) (Additive G) from by
          apply AddEquiv.ext
          intro z
          obtain ⟨a,rfl⟩ := (leray_bijective (stars_leray T (Additive G)) 1).2 z
          rw [proposition_3_81_sheaf,sheafToSingular_kappa,proposition_3_81_one_kappa]))

theorem remark_3_85_evaluation {F : Type} [MulAction G F] [FaithfulSMul G F]
    {x : X} (i : ι) (hi : x ∈ c.U i) (γ : Path x x) :
    (loopValue γ (Additive G) (proposition_3_81 T (Additive G) 1 (cech c h))).toMul =
      (c.flatMonodromy (F := F) h i hi (Flat.classOf γ))⁻¹ := by
  rw [proposition_3_81_transition]
  exact remark_3_85_monodromy c h (stars_cover T) (stars_good T) i hi γ

end FlatClass
end ANNS.ChapterII.Transition
