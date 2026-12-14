module

public import ANNS.ChapterI.BundleDifferentialOperator
public import ANNS.ChapterI.SmoothJetEvaluation

/-! # Every actual smooth differential operator is Frechet continuous

Each output coordinate is a finite linear combination of continuous jet
evaluations. The closed graph theorem therefore proves continuity for the
already constructed smooth-section topology, without a continuity premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

def coordinatePartialEvaluation (j : C.Index) (y : Fin n → ℝ) (hy : y ∈ (C.chart j).target)
    {m : ℕ} (α : SmoothPartials.MultiIndex n m) (b : Fin r) : C.compatible →L[ℂ] ℂ :=
  (SmoothFunctions.partialEvaluation (C.chart j).open_target (C.compact j) y hy (Pi.basisFun ℝ (Fin n)) α).comp
    ((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj j).comp C.compatible.subtypeL))

theorem coordinatePartialEvaluation_apply (j : C.Index) (y : Fin n → ℝ) (hy : y ∈ (C.chart j).target)
    {m : ℕ} (α : SmoothPartials.MultiIndex n m) (b : Fin r) (s : C.compatible) :
    C.coordinatePartialEvaluation j y hy α b s=
      SmoothPartials.coordinatePartial (Pi.basisFun ℝ (Fin n)) α (fun z ↦ C.coordinateValue s j z b) y :=
  SmoothFunctions.partialEvaluation_apply _ _ _ _ _ _ _

variable {m : ℕ} (P : C.DifferentialOperator m)

def operatorCoordinateEvaluation (j : C.Index) (y : Fin n → ℝ) (hy : y ∈ (C.chart j).target) :
    C.compatible →L[ℂ] (Fin r → ℂ) :=
  ContinuousLinearMap.pi fun a ↦ ∑ z : CoordinatePDE.JetIndex n m,∑ b : Fin r,
    P.coefficients j z y a b • C.coordinatePartialEvaluation j y hy z.2 b

theorem operatorCoordinateEvaluation_apply (j : C.Index) (y : Fin n → ℝ) (hy : y ∈ (C.chart j).target)
    (s : C.compatible) : C.operatorCoordinateEvaluation P j y hy s=C.coordinateValue (P.map s) j y := by
  rw [P.expression s j y hy]
  funext a
  simp only [operatorCoordinateEvaluation,ContinuousLinearMap.pi_apply,sum_apply,
    smul_apply,smul_eq_mul,coordinatePartialEvaluation_apply,CoordinatePDE.applyOperator]

theorem differentialOperator_continuous : Continuous P.map := by
  apply FrechetClosedGraph.continuous_of_graph_closed (P.map.restrictScalars ℝ)
  have hc : IsClosed {z : C.compatible × C.compatible |
      ∀ j (y : (C.chart j).target),C.coordinateEvaluation j y z.2=
        C.operatorCoordinateEvaluation P j y y.property z.1} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun y ↦ isClosed_eq
      ((C.coordinateEvaluation j y).continuous.comp continuous_snd)
      ((C.operatorCoordinateEvaluation P j y y.property).continuous.comp continuous_fst)
  convert hc using 1
  ext z
  change (z.2=P.map z.1) ↔ ∀ j (y : (C.chart j).target),C.coordinateEvaluation j y z.2=
    C.operatorCoordinateEvaluation P j y y.property z.1
  constructor
  · intro hz j y
    rw [hz,C.coordinateEvaluation_apply _ j y.property,C.operatorCoordinateEvaluation_apply]
  · intro hz
    apply Subtype.ext
    funext j a
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ (C.chart j).target
    · have H := hz j ⟨y,hy⟩
      rw [C.coordinateEvaluation_apply _ j hy,C.operatorCoordinateEvaluation_apply] at H
      exact congrFun H a
    · rw [(z.2.val j a).property.2 y hy,((P.map z.1).val j a).property.2 y hy]

def differentialOperatorCLM : C.compatible →L[ℂ] C.compatible :=
  ⟨P.map,C.differentialOperator_continuous P⟩

end ANNS.SmoothBundle.CoordinateCover
