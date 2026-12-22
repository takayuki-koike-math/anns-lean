module

public import ANNS.ChapterIII.NadelDecreasingCurrent
public import ANNS.ChapterIII.StrictMatrix
public import ANNS.ChapterIII.WeakComparison

/-! # ANNS III.2.134. Adding the Euclidean square gives a constant matrix lower bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open Plurisubharmonic.PotentialCurrent
open Function

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}



open Strict

theorem square_bound (hf : LocallyIntegrableOn f Ω volume) (hp : nonnegativeTrace Ω f) :
    DominatesTrace Ω (f + Strict.square) (fun v ↦ (OneOne.h (1:Mat n) v v).re) := by
  intro v ψ hn
  have hi : LocallyIntegrableOn (Strict.square (n := n)) (Ω : Set (H n)) volume :=
    (smooth_square (n := n)).continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have he : (∫ x,Strict.square x * traceDir v ψ x) =
      (OneOne.h (1:Mat n) v v).re * ∫ x,ψ x := by
    rw [trace_on_window smooth_square.contDiffOn,← integral_const_mul]
    simp only [show ∀ x : H n, Levi.hessian (Hypersurface.lift Strict.square) x = 1 from matrix_square]
  change (OneOne.h (1:Mat n) v v).re * (∫ x,ψ x) ≤
    ∫ x,(f x + Strict.square x) * traceDir v ψ x
  simp only [add_mul]
  rw [integral_add (trace_integrable hf v ψ) (trace_integrable hi v ψ),he]
  exact le_add_of_nonneg_left (hp v ψ hn)

end ANNS.ChapterIII.Plurisubharmonic.Representation
