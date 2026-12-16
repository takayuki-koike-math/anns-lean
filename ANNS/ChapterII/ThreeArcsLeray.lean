module

public import ANNS.ChapterII.ThreeArcsGenerator
public import ANNS.ChapterII.CechLerayObstruction
public import ANNS.ChapterII.SingularEdgeManifold
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # ANNS Exercise II.3(iii–v). Compare the two covers in the Appendix in all degrees. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open TopologicalComparison Comparison
attribute [local instance] has_ext

theorem finer_leray (G : Type) [AddCommGroup G] : Leray (GX X G) V :=
  SingularEdge.leray_charted (EuclideanSpace ℝ (Fin 1)) total good G

theorem coarse_not_leray (G : Type) [AddCommGroup G] [Nontrivial G] :
    ¬ Leray (GX X G) (coarse X) :=
  not_leray_of_failure refinement total (not_surjective G)

theorem further_refinement (G : Type) [AddCommGroup G] {ι : Type} {W : ι → Opens X}
    (r : Refinement V W) (hw : iSup W = ⊤) :
    Function.Bijective (pullH (GX X G).obj 1 r) :=
  refinement_bijective_one r (finer_leray G) hw

theorem further_split (G : Type) [AddCommGroup G] {ι : Type} {W : ι → Opens X}
    (r : Refinement V W) (hw : iSup W = ⊤) (q : ℕ) :
    pullH (GX X G).obj q r ≫ back (finer_leray G) hw q = 𝟙 _ :=
  exercise_II_3_v_split r (finer_leray G) hw q

end ANNS.ChapterII.OrderedCech.ThreeArcs
