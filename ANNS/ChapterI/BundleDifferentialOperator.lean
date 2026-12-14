module

public import ANNS.ChapterI.PolynomialCoefficientNaturality
public import ANNS.ChapterI.BundleSmoothMultiplication
public import ANNS.ChapterI.BundleChartCompactValues
public import ANNS.ChapterI.ChartTangentMaps

/-! # Global differential operators with their actual coordinate expressions

The data are an operator on genuine compatible smooth sections, ordinary
smooth coefficient matrices, and the defining local differential formula.
There is no symbol-invariance assumption in this definition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

structure DifferentialOperator (m : ℕ) where
  map : C.compatible →ₗ[ℂ] C.compatible
  coefficients : C.Index → CoordinatePDE.Coefficients n r m
  smooth : ∀ j z a b,ContDiffOn ℝ ∞ (fun y ↦ coefficients j z y a b) (C.chart j).target
  expression : ∀ s j y,y ∈ (C.chart j).target →
    C.coordinateValue (map s) j y=CoordinatePDE.applyOperator (coefficients j) (C.coordinateValue s j) y

def phaseCoordinates (f : M → ℂ) (j : C.Index) : (Fin n → ℝ) → ℂ := f ∘ (C.chart j).symm

def covectorCoordinates (j : C.Index) (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) : Fin n → ℂ :=
  fun i ↦ ξ (ChartTangentMaps.inverseTangent (C.chart j) (C.chart j x) (Pi.basisFun ℝ (Fin n) i))

def coordinateSymbol {m : ℕ} (P : C.DifferentialOperator m) (j : C.Index) (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) : B x →ₗ[ℂ] B x :=
  ((C.trivialization j).symmₗ ℂ x).comp
    ((CoordinatePDE.symbol (P.coefficients j) (C.chart j x) (C.covectorCoordinates j x ξ)).comp
      ((C.trivialization j).linearMapAt ℂ x))

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem phaseCoordinates_smooth (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (j : C.Index) :
    ContDiffOn ℝ ∞ (C.phaseCoordinates f j) (C.chart j).target :=
  C.multiplier_coordinate_smooth f hf j

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem phaseCoordinates_derivative (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (j : C.Index) {x : M}
    (hx : x ∈ (C.chart j).source) :
    (fun i ↦ fderiv ℝ (C.phaseCoordinates f j) (C.chart j x) (Pi.basisFun ℝ (Fin n) i))=
      C.covectorCoordinates j x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) := by
  have H := mfderiv_comp (C.chart j x)
    ((hf.mdifferentiable (by simp)) ((C.chart j).symm (C.chart j x)))
    ((ChartTangentMaps.chart_mdifferentiable (C.chart j) (C.chart_smooth j)).mdifferentiableAt_symm
      ((C.chart j).map_source hx))
  rw [(C.chart j).left_inv hx,mfderiv_eq_fderiv] at H
  funext i
  exact congrArg (fun L ↦ L (Pi.basisFun ℝ (Fin n) i)) H

def exponentialMultiply (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (t : ℂ) : C.compatible →L[ℂ] C.compatible :=
  C.smoothMultiply (fun y ↦ Complex.exp (t*f y))
    (((contDiff_const.mul (contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ))).cexp).contMDiff.comp hf)

theorem exponentialMultiply_coordinate (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (t : ℂ)
    (s : C.compatible) (j : C.Index) (y : Fin n → ℝ) (a : Fin r) :
    C.coordinateValue (C.exponentialMultiply f hf t s) j y a=
      Complex.exp (t*C.phaseCoordinates f j y)*C.coordinateValue s j y a := rfl

def symbolPolynomial {m : ℕ} (P : C.DifferentialOperator m) (f : M → ℂ)
    (s : C.compatible) (j : C.Index) (x : M) : Fin r → Polynomial ℂ :=
  CoordinatePDE.operatorPolynomial (P.coefficients j) (C.phaseCoordinates f j)
    (C.coordinateValue s j) (C.chart j x)

theorem symbolPolynomial_eval {m : ℕ} (P : C.DifferentialOperator m) (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (s : C.compatible) (j : C.Index) {x : M}
    (hx : x ∈ (C.chart j).source) (hfx : f x=0) (t : ℂ) :
    (C.trivialization j).symmₗ ℂ x (fun a ↦ (C.symbolPolynomial P f s j x a).eval t)=
      C.glue (P.map (C.exponentialMultiply f hf t s)) x := by
  rw [C.glue_eq _ j hx]
  change _=(C.trivialization j).symmₗ ℂ x
    (C.coordinateValue (P.map (C.exponentialMultiply f hf t s)) j (C.chart j x))
  rw [P.expression _ j _ ((C.chart j).map_source hx)]
  congr 1
  funext a
  exact CoordinatePDE.operatorPolynomial_eval _ (C.chart j).open_target
    (C.phaseCoordinates_smooth f hf j)
    (fun b ↦ (contDiffOn_pi.mp (C.coordinateValue_smooth s j)) b)
    ((C.chart j).map_source hx) (by change f ((C.chart j).symm (C.chart j x))=0; rwa [(C.chart j).left_inv hx]) a t

theorem symbolPolynomial_top {m : ℕ} (P : C.DifferentialOperator m) (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (s : C.compatible) (j : C.Index) {x : M}
    (hx : x ∈ (C.chart j).source) :
    (C.trivialization j).symmₗ ℂ x (fun a ↦ (C.symbolPolynomial P f s j x a).coeff m)=
      C.coordinateSymbol P j x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) (C.glue s x) := by
  have hc : C.coordinateValue s j (C.chart j x)=
      (C.trivialization j).linearMapAt ℂ x (C.glue s x) := by
    rw [C.glue_eq s j hx]
    exact ((C.trivialization j).linearMapAt_symmₗ (C.source_subset j hx) _).symm
  simp only [symbolPolynomial,CoordinatePDE.operatorPolynomial_top,
    C.phaseCoordinates_derivative f hf j hx,hc,coordinateSymbol,LinearMap.comp_apply]

end ANNS.SmoothBundle.CoordinateCover
