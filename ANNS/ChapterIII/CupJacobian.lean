module

public import ANNS.ChapterIII.CupChernProduct
public import ANNS.ChapterIII.PairedLebesgue
public import ANNS.ChapterIII.PairedEvaluation
public import ANNS.ChapterI.OrientedTopFormIntegral

/-! # ANNS III.2, (202)–(203). The signed Jacobian in paired real coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : Type} [TopologicalSpace M] {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

open ComplexGeometry.Atlas.Paired
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open ComplexGeometry.HodgeVolume
open Bidegree.FiberHodge

/-- Real coordinates alternate real and imaginary parts. -/
def coordinateMap (σ : Model n → H n) : Model n → Model n := (join n).symm ∘ σ

def jac (σ : Model n → H n) (x : Model n) := (fderiv ℝ (coordinateMap σ) x).det

theorem coefficient_det (L : Model n →L[ℝ] Model n) (w : Alg n) :
    Frame.realize (n*2) w (fun i => join n (L (Pi.single i 1))) =
      L.det • (2 ^ n * Bidegree.density n w : ℂ) := by
  let alt := (Frame.realize (n*2) w).compContinuousLinearMap (join n).toContinuousLinearMap
  have g := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n*2)))
    alt.toAlternatingMap L.toLinearMap
  rw [← Frame.paired_density,← Frame.realize_apply]
  have e : Frame.paired n = fun i => join n (Pi.single i 1) := by
    funext i
    rw [Frame.paired,Pi.basisFun_apply]
  rw [e]
  simpa only [alt,ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
    Pi.basisFun_apply,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_coe] using g

theorem coord_hasDeriv {σ : Model n → H n} (h : Near σ Ω)
    {x : Model n} (hx : x ∈ simplex (n*2)) :
    HasFDerivAt (coordinateMap σ)
      ((join n).symm.toContinuousLinearMap.comp (fderiv ℝ σ x)) x :=
  (join n).symm.hasFDerivAt.comp x ((h.at_point hx).differentiableAt (by simp)).hasFDerivAt

theorem signed_density {σ : Model n → H n} (h : Near σ Ω)
    {x : Model n} (hx : x ∈ simplex (n*2)) (η : Local Ω) :
    density σ η x = jac σ x •
      (2 ^ n * Bidegree.density n (Bidegree.evaluate Ω (σ x) η) : ℂ) := by
  rw [jac,← coefficient_det]
  have hv : vectors σ x = fun i => join n (fderiv ℝ (coordinateMap σ) x (Pi.single i 1)) := by
    funext i
    rw [(coord_hasDeriv h hx).fderiv,ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearEquiv.apply_symm_apply (join n) _).symm
  rw [density,hv]
  rfl

end ANNS.ChapterIII.IntersectionCup
