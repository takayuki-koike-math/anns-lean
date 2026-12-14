module

public import ANNS.ChapterI.ContinuationScalar
public import ANNS.ChapterI.ContinuationLower

/-! # Smooth positive principal matrix and continuous lower order couplings
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.ScalarPrincipal
open SmoothFields SmoothPartials CoordinatePDE EllipticLocal

variable {n r : ℕ} {A : Coefficients n r 2} {x : Chart n} {U : Set (Chart n)}
    {f : Chart n → Fiber r}

def system (A : Coefficients n r 2) (o : Fin r) :
    UniqueContinuation.System (Fin n) (Chart n) (EllipticLocal.Fiber r) where
  basis := Pi.basisFun ℝ (Fin n)
  a := leading A o
  B := middle A
  C := lower A

theorem system_regular (h : SmoothOn A U)
    (hs : ∀ y ∈ U,NegativeScalar A y) (o : Fin r) :
    (system A o).Regular U := by
  refine ⟨⟨?_,?_,fun y hy ↦ positive (hs y hy) o⟩,middle_continuous h,lower_continuous h⟩
  · intro i j
    have ht : ContDiffOn ℝ ∞ (fun y ↦ topMatrix A y o o i j) U :=
      ((layer_smooth h [i,j] o o).add (layer_smooth h [j,i] o o)).div_const 2
    exact (Complex.reCLM.contDiff.comp_contDiffOn ht).neg
  · intro y _ i j
    change leading A o y i j = leading A o y j i
    unfold leading
    rw [top_swap]

end ANNS.ScalarPrincipal
