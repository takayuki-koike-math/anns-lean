module

public import ANNS.ChapterI.DualConnectionMatrices

/-! # The actual frame-change rule for a connection on forms

Differentiating a variable coefficient map produces the derivative-of-frame
term. The usual matrix transformation law then implies covariance of `d + A ∧`
in every form degree. No covariance of the differential operator is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.ConnectionForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ)

local instance instConnectionGaugeFormGroup : NormedAddCommGroup (Form E F p) := inferInstance
local instance instConnectionGaugeFormReal : NormedSpace ℝ (Form E F p) := inferInstance
local instance instConnectionGaugeFormComplex : NormedSpace ℂ (Form E F p) := inferInstance
local instance instConnectionGaugeEndGroup : NormedAddCommGroup (F →L[ℂ] F) := inferInstance
local instance instConnectionGaugeEndReal : NormedSpace ℝ (F →L[ℂ] F) := inferInstance

def realCoefficientAction : (F →L[ℂ] F) →L[ℝ] Form E F p →L[ℝ] Form E F p :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Form E F p) (Form E F p) ℝ ℝ).comp
    ((coefficientAction E F p).restrictScalars ℝ)

theorem fderiv_coefficientAction (g : E → (F →L[ℂ] F)) (η : E → Form E F p)
    {x : E} (hg : DifferentiableAt ℝ g x) (hη : DifferentiableAt ℝ η x) (u : E) :
    fderiv ℝ (fun y ↦ coefficientAction E F p (g y) (η y)) x u=
      coefficientAction E F p (g x) (fderiv ℝ η x u)+
        coefficientAction E F p (fderiv ℝ g x u) (η x) := by
  have H := (realCoefficientAction E F p).hasFDerivAt_of_bilinear hg.hasFDerivAt hη.hasFDerivAt
  exact congrArg (fun L ↦ L u) H.fderiv

theorem extDeriv_coefficientAction (g : E → (F →L[ℂ] F)) (η : E → Form E F p)
    {x : E} (hg : DifferentiableAt ℝ g x) (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ coefficientAction E F p (g y) (η y)) x=
      coefficientAction E F (p+1) (g x) (extDeriv η x)+
        action E F p (η x) (fderiv ℝ g x) := by
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.add_apply,coefficientAction_apply,action_apply,
    fderiv_coefficientAction E F p g η hg hη,map_sum,map_zsmul,smul_add,Finset.sum_add_distrib]

def covariantExterior (A : E → OneForm E F) (η : E → Form E F p) (x : E) : Form E F (p+1) :=
  extDeriv η x+action E F p (η x) (A x)

theorem covariantExterior_apply (A : E → OneForm E F) (η : E → Form E F p)
    (x : E) (v : Fin (p+1) → E) :
    covariantExterior E F p A η x v=
      ∑ i : Fin (p+1),((-1 : ℤ)^i.val) •
        (fderiv ℝ η x (v i) (i.removeNth v)+A x (v i) (η x (i.removeNth v))) := by
  simp only [covariantExterior,ContinuousAlternatingMap.add_apply,extDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,action_apply,smul_add,Finset.sum_add_distrib]

theorem covariantExterior_gauge (g : E → (F →L[ℂ] F)) (A B : E → OneForm E F)
    (η : E → Form E F p) {x : E} (hg : DifferentiableAt ℝ g x)
    (hη : DifferentiableAt ℝ η x)
    (hAB : ∀ u, fderiv ℝ g x u+(A x u).comp (g x)=(g x).comp (B x u)) :
    covariantExterior E F p A (fun y ↦ coefficientAction E F p (g y) (η y)) x=
      coefficientAction E F (p+1) (g x) (covariantExterior E F p B η x) := by
  ext v
  rw [covariantExterior_apply,coefficientAction_apply,covariantExterior_apply]
  simp only [map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_coefficientAction E F p g η hg hη]
  have H := congrArg (fun L : F →L[ℂ] F ↦ L (η x (i.removeNth v))) (hAB (v i))
  change fderiv ℝ g x (v i) (η x (i.removeNth v))+
    A x (v i) (g x (η x (i.removeNth v)))=g x (B x (v i) (η x (i.removeNth v))) at H
  simp only [ContinuousAlternatingMap.add_apply,coefficientAction_apply,map_add]
  rw [add_assoc,H]

theorem covariantExterior_eventuallyEq (A : E → OneForm E F)
    {η θ : E → Form E F p} {x : E} (h : η =ᶠ[𝓝 x] θ) :
    covariantExterior E F p A η x=covariantExterior E F p A θ x := by
  rw [covariantExterior,covariantExterior,h.extDeriv_eq,h.eq_of_nhds]

end ANNS.ConnectionForms
