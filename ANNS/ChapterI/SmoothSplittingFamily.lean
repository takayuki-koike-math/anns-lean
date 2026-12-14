module

public import ANNS.ChapterI.SmoothRightInverse
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A global smooth splitting for trivial bundles, part of ANNS I.8.5

Local right inverses are constructed from surjectivity and patched by a smooth
partition of unity. This handles smooth families between fixed vector spaces;
the transition-compatible construction for arbitrary bundles remains separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff Manifold

namespace ANNS.SmoothRightInverse

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_global_smooth_rightInverse {B : X → E →L[ℝ] F}
    (hB : ContDiff ℝ ∞ B) (hsurj : ∀ x,Surjective (B x)) :
    ∃ S : X → F →L[ℝ] E,ContDiff ℝ ∞ S ∧
      ∀ x,(B x).comp (S x)=ContinuousLinearMap.id ℝ F := by
  classical
  choose W hW hxW _ S hS hBS using fun x ↦ exists_smooth_rightInverse
    isOpen_univ hB.contDiffOn (mem_univ x) (hsurj x)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,X) isClosed_univ W hW
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hxW x⟩)
  let τ := ρ.toPartitionOfUnity
  let R : X → F →L[ℝ] E := fun x ↦ ∑ i ∈ τ.finsupport x,ρ i x • S i x
  have hR : ContDiff ℝ ∞ R := by
    have hc := (hρ.contMDiff_finsum_smul hW (fun i ↦ (hS i).contMDiffOn)).contDiff
    convert hc using 1
    funext x
    exact τ.sum_finsupport_smul_eq_finsum S
  refine ⟨R,hR,fun x ↦ ?_⟩
  change (B x).comp (∑ i ∈ τ.finsupport x,ρ i x • S i x)=_
  ext y
  simp only [ContinuousLinearMap.comp_apply,sum_apply,
    smul_apply,map_sum,map_smul,ContinuousLinearMap.id_apply]
  calc
    ∑ i ∈ τ.finsupport x,ρ i x • B x (S i x y) =
        ∑ i ∈ τ.finsupport x,ρ i x • y := by
      apply Finset.sum_congr rfl
      intro i hi
      have hxi : x ∈ W i := hρ i (subset_closure ((τ.mem_finsupport x).mp hi))
      have hi := congrArg (fun T : F →L[ℝ] F ↦ T y) (hBS i x hxi)
      change B x (S i x y)=y at hi
      rw [hi]
    _ = y := by
      rw [← Finset.sum_smul]
      change (∑ i ∈ τ.finsupport x,τ i x) • y=y
      rw [τ.sum_finsupport (mem_univ x)]
      exact one_smul ℝ _

end ANNS.SmoothRightInverse
