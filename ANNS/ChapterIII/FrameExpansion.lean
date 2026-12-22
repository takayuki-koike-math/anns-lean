module

public import ANNS.ChapterIII.FrameRealization

/-! # ANNS III.2.100. Expansion of a complex exterior form on an arbitrary real frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

theorem evaluate_prepend (v : Fin (d+1) → H n) (u : Letters n) (w : Alg n) :
    evaluate v (ι ℂ u * w) =
      ∑ i, (-1 : ℂ)^i.val * evalOne (v i) u * evaluate (i.removeNth v) w := by
  have he : (evaluate v).comp (LinearMap.mulLeft ℂ (ι ℂ u)) =
      ∑ i, ((-1 : ℂ)^i.val * evalOne (v i) u) • evaluate (i.removeNth v) := by
    apply ExteriorAlgebra.lhom_ext
    intro r
    apply AlternatingMap.ext
    intro a
    have hh : ιMulti ℂ (r+1) (Fin.cons u a) = ι ℂ u * ιMulti ℂ r a := by
      rw [ιMulti_succ_apply,Fin.cons_zero]
      have h' : vecTail (Fin.cons u a) = a := funext fun i ↦ by simp [vecTail]
      rw [h']
    simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,← hh]
    by_cases h : r = d
    · subst r
      rw [evaluate_det,Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evaluate_det]
      simp only [of_apply,Fin.cons_zero]
      congr 2
    · simp only [evaluate_other _ _ (show r+1 ≠ d+1 by omega),evaluate_other _ _ h,
        mul_zero,Finset.sum_const_zero]
  simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul] using DFunLike.congr_fun he w

end ANNS.ChapterIII.Bidegree.Frame
