module

public import ANNS.ChapterI.ConnectionTestOperators
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # The dual connection matrix and its actual pairing rule

For a trivial coefficient bundle the dual matrix is the negative transpose.
It is smooth when the original matrix is smooth. The degree-zero pairing
Leibniz rule is proved from the derivative of evaluation, and the induced
current operator transposes this explicitly constructed dual test connection.
The full exterior pairing/integration-by-parts theorem remains separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open TopologicalSpace
open scoped ContDiff

namespace ANNS.ConnectionForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

local instance instDualConnectionMatricesDualGroup : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance instDualConnectionMatricesDualComplex : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance
local instance instDualConnectionMatricesDualReal : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance instDualConnectionMatricesEndGroup :
    NormedAddCommGroup ((F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] ℂ)) := inferInstance
local instance instDualConnectionMatricesEndComplex :
    NormedSpace ℂ ((F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] ℂ)) := inferInstance
local instance instDualConnectionMatricesOneGroup : NormedAddCommGroup (OneForm E F) := inferInstance
local instance instDualConnectionMatricesOneReal : NormedSpace ℝ (OneForm E F) := inferInstance
local instance instDualConnectionMatricesDualOneGroup : NormedAddCommGroup (OneForm E (F →L[ℂ] ℂ)) := inferInstance
local instance instDualConnectionMatricesDualOneReal : NormedSpace ℝ (OneForm E (F →L[ℂ] ℂ)) := inferInstance

def dualMatrix : (F →L[ℂ] F) →L[ℂ] ((F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] ℂ)) :=
  -(ContinuousLinearMap.compL ℂ F F ℂ).flip

def dualOneForm : OneForm E F →L[ℝ] OneForm E (F →L[ℂ] ℂ) :=
  ((dualMatrix F).restrictScalars ℝ).postcomp E

theorem dualOneForm_apply (A : OneForm E F) (v : E) (ℓ : F →L[ℂ] ℂ) (u : F) :
    dualOneForm E F A v ℓ u=-ℓ (A v u) := rfl

theorem dual_pairing_cancellation (A : OneForm E F) (v : E) (ℓ : F →L[ℂ] ℂ) (u : F) :
    ℓ (A v u)+dualOneForm E F A v ℓ u=0 := by
  rw [dualOneForm_apply,add_neg_cancel]

theorem dualOneForm_smooth (A : E → OneForm E F) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x ↦ dualOneForm E F (A x)) := (dualOneForm E F).contDiff.comp hA

def covariantDerivative (A : E → OneForm E F) (f : E → F) (x v : E) : F :=
  fderiv ℝ f x v+A x v (f x)

theorem pairing_leibniz (A : E → OneForm E F) (f : E → F) (η : E → (F →L[ℂ] ℂ))
    {x : E} (hf : DifferentiableAt ℝ f x) (hη : DifferentiableAt ℝ η x) (v : E) :
    fderiv ℝ (fun y ↦ η y (f y)) x v=
      covariantDerivative E (F →L[ℂ] ℂ) (fun y ↦ dualOneForm E F (A y)) η x v (f x)+
        η x (covariantDerivative E F A f x v) := by
  have Hr := (ContinuousLinearMap.restrictScalarsL ℂ F ℂ ℝ ℝ).hasFDerivAt.comp x hη.hasFDerivAt
  have H := Hr.clm_apply hf.hasFDerivAt
  have Hv := congrArg (fun L ↦ L v) H.fderiv
  change fderiv ℝ (fun y ↦ η y (f y)) x v=
    η x (fderiv ℝ f x v)+(fderiv ℝ η x v) (f x) at Hv
  rw [Hv]
  simp only [covariantDerivative,add_apply,dualOneForm_apply,map_add]
  ring

def dualTestConnection (p : ℕ) (U : Opens E) (A : E → OneForm E F) (hA : ContDiff ℝ ∞ A) :
    ExteriorDerivative.Tests E (F →L[ℂ] ℂ) p U →L[ℂ]
      ExteriorDerivative.Tests E (F →L[ℂ] ℂ) (p+1) U :=
  testConnection E (F →L[ℂ] ℂ) p U (fun x ↦ dualOneForm E F (A x)) (dualOneForm_smooth E F A hA)

def currentConnectionFromPrimal (p q : ℕ) (U : Opens E)
    (A : E → OneForm E F) (hA : ContDiff ℝ ∞ A) :
    StrongDual ℂ (ExteriorDerivative.Tests E (F →L[ℂ] ℂ) (p+1) U) →L[ℂ]
      StrongDual ℂ (ExteriorDerivative.Tests E (F →L[ℂ] ℂ) p U) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (dualTestConnection E F p U A hA)

theorem currentConnectionFromPrimal_apply (p q : ℕ) (U : Opens E)
    (A : E → OneForm E F) (hA : ContDiff ℝ ∞ A)
    (T : StrongDual ℂ (ExteriorDerivative.Tests E (F →L[ℂ] ℂ) (p+1) U))
    (η : ExteriorDerivative.Tests E (F →L[ℂ] ℂ) p U) :
    currentConnectionFromPrimal E F p q U A hA T η=
      (-1 : ℂ)^(q+1)*T (dualTestConnection E F p U A hA η) := rfl

end ANNS.ConnectionForms
