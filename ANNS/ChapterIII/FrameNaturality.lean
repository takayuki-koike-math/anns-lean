module

public import ANNS.ChapterIII.FrameRealization

/-! # ANNS III.2.96. Pullback on real alternating maps agrees with complex cotangent pullback -/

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

variable (M : Matrix (Fin n) (Fin m) ℂ)

theorem evalOne_pull (u : Letters n) (v : H m) :
    evalOne v (cotangent M u) = evalOne (M *ᵥ v) u := by
  change evalOne v (letter .hol (splitHol n u ᵥ* M) +
    letter .anti (splitAnti n u ᵥ* (M.map (starRingEnd ℂ)))) = _
  rw [map_add,hol,anti]
  have hc : conj (M *ᵥ v) = M.map (starRingEnd ℂ) *ᵥ conj v := by
    funext i
    simp [mulVec,dotProduct,map_sum]
  change _ = splitHol n u ⬝ᵥ (M *ᵥ v) + splitAnti n u ⬝ᵥ conj (M *ᵥ v)
  rw [hc,dotProduct_mulVec,dotProduct_mulVec]

theorem evaluate_pull (v : Fin d → H m) (w : Alg n) :
    evaluate v (back M w) = evaluate (fun i ↦ M *ᵥ v i) w := by
  have he : (evaluate v).comp (back M).toLinearMap =
      evaluate (fun i ↦ M *ᵥ v i) := by
    apply ExteriorAlgebra.lhom_ext
    intro r
    apply AlternatingMap.ext
    intro u
    change evaluate v (ExteriorAlgebra.map (cotangent M) (ιMulti ℂ r u)) = _
    rw [ExteriorAlgebra.map_apply_ιMulti]
    rw [LinearMap.compAlternatingMap_apply]
    by_cases hr : r = d
    · subst r
      simp only [evaluate_det,Function.comp_apply,evalOne_pull]
    · rw [evaluate_other _ _ hr,evaluate_other _ _ hr]
  exact DFunLike.congr_fun he w

theorem realize_pull (L : H m →L[ℂ] H n) (v : Fin d → H m) (w : Alg n) :
    realize d w (fun i ↦ L (v i)) =
      realize d (back (LinearMap.toMatrix' L.toLinearMap) w) v := by
  simp only [realize_apply,evaluate_pull,LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe]

end ANNS.ChapterIII.Bidegree.Frame
