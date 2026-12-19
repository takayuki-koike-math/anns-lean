module

public import ANNS.ChapterIII.TensorMetricGram

/-! # ANNS III.2.105. Uniqueness of the pointwise Lefschetz adjoint for E-valued forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

variable {A : Mat n} {M : Mat r} {f f' u v : Coeff n r}

theorem fiber_zero (A : Mat n) (M : Mat r) (v : Coeff n r) : fiber A M 0 v = 0 := by
  simp [fiber,metricGram]

theorem fiber_sub (A : Mat n) (M : Mat r) (v u w : Coeff n r) :
    fiber A M (v-u) w = fiber A M v w - fiber A M u w := by
  have he (i j : Fin r) : metricGram A ((v-u) j) (w i) =
      metricGram A (v j) (w i) - metricGram A (u j) (w i) := by
    simp only [metricGram,Pi.sub_apply,sub_eq_add_neg,← neg_one_smul ℂ (u j)]
    rw [map_add,map_smul,gram_add,gram_smul,neg_one_mul]
  simp only [fiber,he,mul_sub,Finset.sum_sub_distrib]

theorem fiber_ext (ha : A.PosDef) (hm : M.PosDef)
    (h : ∀ w,fiber A M f w = fiber A M f' w) : f = f' := by
  by_contra he
  have hp := fiber_pos ha hm (sub_ne_zero.mpr he)
  rw [fiber_sub,h,sub_self] at hp
  exact (lt_irrefl _ hp)

theorem fiber_lower (ha : A.PosDef) (M : Mat r) (v w : Coeff n r) :
    fiber A M (lower A ∘ v) w = fiber A M v (wedgeOp A ∘ w) := by
  simp only [fiber,Function.comp_apply,lower_adjoint ha]

theorem fiber_lift_unique (ha : A.PosDef) (hm : M.PosDef)
    (h : ∀ w,fiber A M u w = fiber A M v (wedgeOp A ∘ w)) :
    u = (starEquiv ha).symm ∘ wedgeOp A ∘ starEquiv ha ∘ v :=
  fiber_ext ha hm fun w ↦ (h w).trans (fiber_lower ha M _ _).symm

theorem fiber_orthogonal (A : Mat n) (M : Mat r)
    (hu : ∀ j,ofType p q (u j)) (hv : ∀ j,ofType k l (v j))
    (he : (p,q) ≠ (k,l)) : fiber A M u v = 0 := by
  exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦
    mul_eq_zero_of_right _ (gram_orthogonal (back_type _ (hu _)) (hv _) he)

end ANNS.ChapterIII.Bidegree.FiberHodge
