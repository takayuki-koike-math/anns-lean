module

public import ANNS.ChapterI.EllipticSecondCommutator
public import ANNS.ChapterI.EllipticSectionCutoff
public import ANNS.ChapterI.PrincipalSymbolIndependence

/-! # The double commutator with a real multiplier on a general vector bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
variable (Q : C.DifferentialOperator 2)
    {a : M → ℝ} (ha : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
include ha in
theorem phase_real (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source) (i : Fin n) :
    diff [i] (C.phaseCoordinates (fun y ↦ (a y : ℂ)) j) (C.chart j x) =
      Complex.ofReal (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) a x
        (ChartTangentMaps.inverseTangent (C.chart j) (C.chart j x) (Pi.basisFun ℝ (Fin n) i))) := by
  have he := C.phaseCoordinates_derivative _ (Complex.ofRealCLM.contMDiff.comp ha) j hx
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ Complex.ofRealCLM := Complex.ofRealCLM.contMDiff
  rw [mfderiv_comp x (hm.mdifferentiable (by simp) _)
    (ha.mdifferentiable (by simp) _),mfderiv_eq_fderiv,Complex.ofRealCLM.fderiv] at he
  exact congrFun he i

theorem double_commutator (s : C.compatible) (x : M) :
    C.glue (Q.map (C.realCut ha (C.realCut ha s))) x -
      (2 * (a x : ℂ)) • C.glue (Q.map (C.realCut ha s)) x +
      (a x : ℂ)^2 • C.glue (Q.map s) x =
    (2:ℂ) • C.realPrincipalSymbol Q x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) a x) (C.glue s x) := by
  let j := (C.covers x).choose
  have hx := (C.covers x).choose_spec
  let ξ : Chart n := fun i ↦ mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) a x
    (ChartTangentMaps.inverseTangent (C.chart j) (C.chart j x) (Pi.basisFun ℝ (Fin n) i))
  let c := C.phaseCoordinates (fun y ↦ (a y : ℂ)) j
  have hc : ContDiffOn ℝ ∞ c (C.chart j).target :=
    C.phaseCoordinates_smooth _ (Complex.ofRealCLM.contMDiff.comp ha) j
  let L := (C.trivialization j).symmₗ ℂ x
  let R := (C.trivialization j).linearMapAt ℂ x
  have hu (t : C.compatible) : C.glue (Q.map t) x =
      L (applyOperator (Q.coefficients j) (C.coordinateValue t j) (C.chart j x)) :=
    (C.glue_eq _ j hx).trans (congrArg L (Q.expression t j _ ((C.chart j).map_source hx)))
  have hv : C.coordinateValue s j (C.chart j x) = R (C.glue s x) := by
    rw [C.glue_eq s j hx]
    exact ((C.trivialization j).linearMapAt_symmₗ (C.source_subset j hx) _).symm
  have ha' : c (C.chart j x) = (a x : ℂ) := by
    change (a ((C.chart j).symm (C.chart j x)) : ℂ) = _
    rw [(C.chart j).left_inv hx]
  have he := congrArg L (double_operator (C.chart j).open_target ((C.chart j).map_source hx)
    hc (C.coordinateValue_smooth s j) ξ (C.phase_real ha j hx) (Q.coefficients j))
  rw [map_add,map_sub,map_smul,map_smul,map_smul,ha',hv] at he
  rw [hu,hu,hu]
  exact he

end ANNS.SmoothBundle.CoordinateCover
