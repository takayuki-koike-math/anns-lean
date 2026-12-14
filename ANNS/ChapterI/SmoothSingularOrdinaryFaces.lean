module

public import ANNS.ChapterI.SmoothSingularOrdinary
public import ANNS.ChapterI.SimplexStandardFaces

/-! # Face compatibility for the actual smooth-to-ordinary inclusion -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSingular
open SimplexCurrents SmallSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

theorem ordinary_face (σ : Simplex E M (n+1)) (i : Fin (n+2)) :
    ordinary (face σ i)=(singular M).δ i (ordinary σ) := by
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change σ.val ⟨SimplexCurrents.face n i (fromStandard n x.down).val,
    face_mem n i (fromStandard n x.down).property⟩=σ.val (fromStandard (n+1) (x.down.map i.succAbove))
  rw [fromStandard_face]

theorem toSimplicial_face (σ : Simplex E M (n+1)) (i : Fin (n+2)) :
    toSimplicial (face σ i)=(simplicial E M).δ i (toSimplicial σ) :=
  Subtype.ext (ordinary_face σ i)

theorem simplexEquiv_symm_face (σ : (simplicial E M) _⦋n+1⦌) (i : Fin (n+2)) :
    (simplexEquiv n).symm ((simplicial E M).δ i σ)=face ((simplexEquiv (n+1)).symm σ) i := by
  apply (simplexEquiv n).injective
  rw [Equiv.apply_symm_apply]
  change _=toSimplicial (face ((simplexEquiv (n+1)).symm σ) i)
  rw [toSimplicial_face]
  exact congrArg ((simplicial E M).δ i) ((simplexEquiv (n+1)).apply_symm_apply σ).symm

end ANNS.SmoothSingular
