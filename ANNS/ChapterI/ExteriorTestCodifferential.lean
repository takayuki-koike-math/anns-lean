module

public import ANNS.ChapterI.ExteriorCoordinateLaplacian
public import ANNS.ChapterI.EuclideanHodgeFormalAdjoint

/-! # LF-continuous coordinate codifferentials and Laplacians

The operators act on the actual smooth compactly supported test forms.
Their continuity is inherited from mathlib's LF directional derivative and
continuous linear postcomposition. The scalar one-form operator is identified
with the previously constructed determinant/Hodge-star codifferential.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open ContinuousAlternatingMap TopologicalSpace
open scoped ContDiff Distributions Classical

namespace ANNS.ExteriorSymbol
open ExteriorDerivative

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def testCodifferential (U : Opens E) (v : ι → E) (p : ℕ) :
    Tests E F (p+1) U →L[ℂ] Tests E F p U :=
  -∑ i,(TestFunction.postcompCLM (contractionCLM (v i) p)).comp
    (TestFunction.lineDerivCLM ℂ (v i))

theorem testCodifferential_apply (U : Opens E) (v : ι → E) (p : ℕ)
    (a : Tests E F (p+1) U) (x : E) :
    testCodifferential U v p a x=coordinateCodifferential v p a x := by
  simp only [testCodifferential,_root_.neg_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    TestFunction.postcompCLM_apply,Function.comp_apply,coordinateCodifferential]
  congr 1

def testLaplace (U : Opens E) (v : ι → E) : (p : ℕ) → Tests E F p U →L[ℂ] Tests E F p U
  | 0 => (testCodifferential U v 0).comp (testD E F 0 U)
  | p+1 => (testCodifferential U v (p+1)).comp (testD E F (p+1) U)+
      (testD E F p U).comp (testCodifferential U v p)

theorem testLaplace_apply (U : Opens E) (v : ι → E) (p : ℕ)
    (a : Tests E F p U) (x : E) : testLaplace U v p a x=coordinateLaplace v p a x := by
  have hd (q : ℕ) (f : Tests E F q U) :
      (testD E F q U f : E → E [⋀^Fin (q+1)]→L[ℝ] F)=extDeriv f :=
    funext (testD_apply E F q U f)
  have hc (q : ℕ) (f : Tests E F (q+1) U) :
      (testCodifferential U v q f : E → E [⋀^Fin q]→L[ℝ] F)=coordinateCodifferential v q f :=
    funext (testCodifferential_apply U v q f)
  cases p with
  | zero =>
    change testCodifferential U v 0 (testD E F 0 U a) x= _
    rw [testCodifferential_apply,hd]
    rfl
  | succ p =>
    change testCodifferential U v (p+1) (testD E F (p+1) U a) x+
      testD E F p U (testCodifferential U v p a) x= _
    rw [testCodifferential_apply,hd,testD_apply,hc]
    rfl

theorem testLaplace_eq_second_derivatives (U : Opens E) (v : ι → E) (p : ℕ)
    (a : Tests E F p U) (x : E) :
    testLaplace U v p a x= -∑ i,fderiv ℝ (fun y ↦ fderiv ℝ a y (v i)) x (v i) := by
  rw [testLaplace_apply]
  exact coordinateLaplace_eq_second_derivatives v p a.contDiff x

end ANNS.ExteriorSymbol

namespace ANNS.EuclideanHodge
open BoxFormStokes ExteriorSymbol

theorem coordinateCodifferential_eq_hodge (n : ℕ)
    {a : Model n → Model n [⋀^Fin 1]→L[ℝ] ℂ} {x : Model n}
    (ha : DifferentiableAt ℝ a x) :
    coordinateCodifferential (frame n) 0 a x=codifferentialOne n a x := by
  ext w
  rw [codifferentialOne_coefficient n ha]
  simp only [coordinateCodifferential,ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply,contraction_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ a x (frame n i) (Matrix.vecCons (frame n i) w)=
    fderiv ℝ a x (frame n i) (fun _ ↦ frame n i)
  congr 1
  funext j
  fin_cases j
  rfl

end ANNS.EuclideanHodge
