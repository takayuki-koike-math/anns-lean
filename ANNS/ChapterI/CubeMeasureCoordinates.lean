module

public import ANNS.ChapterI.CubeCoefficientOperators
public import ANNS.ChapterI.CubeStandardCoordinates
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Product Lebesgue measure and oriented coordinates on the recursive cube

The recursive model uses the ordinary product measure, starting with the
one-point zero-dimensional space. The ordered frame is the first coordinate
vector followed by the ordered frame on the remaining coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube

instance modelMeasurable : (n : ℕ) → MeasurableSpace (Model n)
  | 0 => inferInstanceAs (MeasurableSpace (Fin 0 → ℝ))
  | n+1 => letI := modelMeasurable n; inferInstanceAs (MeasurableSpace (ℝ × Model n))

instance modelBorel : (n : ℕ) → BorelSpace (Model n)
  | 0 => inferInstanceAs (BorelSpace (Fin 0 → ℝ))
  | n+1 => letI := modelBorel n; inferInstanceAs (BorelSpace (ℝ × Model n))

def productVolume : (n : ℕ) → Measure (Model n)
  | 0 => Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))
  | n+1 => (volume : Measure ℝ).prod (productVolume n)

instance modelMeasureSpace (n : ℕ) : MeasureSpace (Model n) where
  toMeasurableSpace := modelMeasurable n
  volume := productVolume n

instance modelHaar : (n : ℕ) → Measure.IsAddHaarMeasure (volume : Measure (Model n))
  | 0 => inferInstanceAs (Measure.IsAddHaarMeasure (volume : Measure (Fin 0 → ℝ)))
  | n+1 => by
    let := modelHaar n
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (productVolume n))
    infer_instance

def frame : (n : ℕ) → Fin n → Model n
  | 0 => Fin.elim0
  | n+1 => Fin.cons (1,0) (fun i ↦ (0,frame n i))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contraction_frame (n : ℕ) (a : Model (n+1) [⋀^Fin (n+1)]→L[ℝ] F) :
    FormHomotopy.timeContraction a (frame n)=a (frame (n+1)) := rfl

def coefficient (n : ℕ) (η : Model n → Model n [⋀^Fin n]→L[ℝ] F) (x : Model n) : F := η x (frame n)

theorem coefficient_continuous (n : ℕ) (η : Model n → Model n [⋀^Fin n]→L[ℝ] F)
    (hη : Continuous η) : Continuous (coefficient n η) := (continuous_eval_const (frame n)).comp hη

theorem coefficient_support (n : ℕ) (η : Model n → Model n [⋀^Fin n]→L[ℝ] F) :
    tsupport (coefficient n η) ⊆ tsupport η := by
  exact tsupport_comp_subset (g := fun a : Model n [⋀^Fin n]→L[ℝ] F ↦ a (frame n)) rfl η

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem coefficient_integrable (n : ℕ) (η : ExteriorDerivative.Tests (Model n) F n (domain n)) :
    Integrable (coefficient n η) :=
  (coefficient_continuous n η η.contDiff.continuous).integrable_of_hasCompactSupport
    (η.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (coefficient_support n η))

end ANNS.CompactCube
