module

public import ANNS.ChapterII.PrimitiveSmallEdge
public import ANNS.ChapterI.SmoothSubdivisionSmall

/-! # ANNS II.3.84. Equality of classes can be tested modulo a vertex coboundary on small smooth edges. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext
open SimplicialCochains

abbrev Cy (S : SSet.{0}) := NonnegativeCohomology.cycles (differential S ℂ) 1
def oneClass {S : SSet.{0}} (z : Cy S) := NonnegativeCohomology.classOf _ (differential_square S ℂ) 1 z

theorem eq_of_boundary {S : SSet.{0}} (u v : Cy S) (w : Cochain S ℂ 0)
    (h : ∀ σ, u.val σ - v.val σ = w (S.δ 0 σ) - w (S.δ 1 σ)) : oneClass u = oneClass v := by
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨w,Subtype.ext ?_⟩
  funext σ
  change differential S ℂ 0 w σ = u.val σ - v.val σ
  rw [h,differential_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,sub_eq_add_neg]

def pullCycle {S T : SSet.{0}} (f : S ⟶ T) (z : Cy T) : Cy S :=
  NonnegativeCohomology.cyclesMap _ _ (pullback ℂ f) (pullback_differential ℂ f) 1 z

variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {κ : Type} (U : κ → Opens M)


theorem small_class_eq (hu : iSup U = ⊤) (u v : Cy (simplicial E M)) (w : M → ℂ)
    (h : ∀ (σ : Simplex E M 1) (i : κ), (∀ x, σ.val x ∈ U i) →
      u.val (toSimplicial σ) - v.val (toSimplicial σ) = w (vertex E σ 0) - w (vertex E σ 1)) :
    oneClass u = oneClass v := by
  let V := fun i ↦ (U i : Set M)
  let S := SmoothSubdivision.cover E M V
  have covers (x : M) : ∃ i,x ∈ V i := ⟨pick hu x,pick_mem hu x⟩
  apply (SmoothSubdivision.restriction_bijective E M V (fun i ↦ (U i).isOpen) covers ℂ 1).1
  let W : Cochain (S : SSet) ℂ 0 := fun σ ↦
    w (((simplexEquiv 0).symm σ.val).val SimplexCurrents.zeroPoint)
  apply eq_of_boundary (pullCycle S.ι u) (pullCycle S.ι v) W
  intro z
  obtain ⟨i,hi⟩ := (SmallSingular.mem_cover_iff M V _ z.val.val).mp z.property
  let y : (subsetSimplicial E M (V i)) _⦋1⦌ :=
    ⟨z.val,(SmoothSingular.mem_inSubset_iff _ _ _).mpr hi⟩
  have e := h (simplexOfSubset y) i (simplexOfSubset_mem y)
  have he : toSimplicial (simplexOfSubset y) = z.val := (simplexEquiv 1).apply_symm_apply z.val
  rw [he] at e
  change u.val z.val - v.val z.val =
    w (((simplexEquiv 0).symm ((simplicial E M).δ 0 z.val)).val SimplexCurrents.zeroPoint) -
      w (((simplexEquiv 0).symm ((simplicial E M).δ 1 z.val)).val SimplexCurrents.zeroPoint)
  rw [simplexEquiv_symm_face,simplexEquiv_symm_face]
  exact e

end ANNS.ChapterII.Primitive
