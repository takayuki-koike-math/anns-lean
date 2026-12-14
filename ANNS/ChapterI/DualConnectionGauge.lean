module

public import ANNS.ChapterI.ConnectionGaugeCalculus

/-! # Dualizing the gauge law

Differentiating the inverse-frame identity proves the negative-transpose
connection transformation rule. The dual gauge law is not assumed separately.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Function Filter Topology
open scoped ContDiff

namespace ANNS.ConnectionForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

local instance instDualConnectionGaugeEndGroup : NormedAddCommGroup (F →L[ℂ] F) := inferInstance
local instance instDualConnectionGaugeEndReal : NormedSpace ℝ (F →L[ℂ] F) := inferInstance
local instance instDualConnectionGaugeEndComplex : NormedSpace ℂ (F →L[ℂ] F) := inferInstance
local instance instDualConnectionGaugeDualGroup : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance instDualConnectionGaugeDualReal : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance instDualConnectionGaugeDualComplex : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance
local instance instDualConnectionGaugeDualEndGroup :
    NormedAddCommGroup ((F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] ℂ)) := inferInstance
local instance instDualConnectionGaugeDualEndReal :
    NormedSpace ℝ ((F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] ℂ)) := inferInstance

def transposeMatrix : (F →L[ℂ] F) →L[ℂ] ((F →L[ℂ] ℂ) →L[ℂ] (F →L[ℂ] ℂ)) :=
  (ContinuousLinearMap.compL ℂ F F ℂ).flip

def realComposition : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (F →L[ℂ] F) (F →L[ℂ] F) ℝ ℝ).comp
    ((ContinuousLinearMap.compL ℂ F F F).restrictScalars ℝ)

theorem inverse_frame_derivative (g h : E → (F →L[ℂ] F)) {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (hleft : (fun y ↦ (h y).comp (g y)) =ᶠ[𝓝 x] (fun _ ↦ ContinuousLinearMap.id ℂ F))
    (hright : (g x).comp (h x)=ContinuousLinearMap.id ℂ F) (u : E) (v : F) :
    fderiv ℝ h x u v= -h x (fderiv ℝ g x u (h x v)) := by
  have Hd := (realComposition F).hasFDerivAt_of_bilinear hh.hasFDerivAt hg.hasFDerivAt
  have H := congrArg (fun L : E →L[ℝ] (F →L[ℂ] F) ↦ L u (h x v)) Hd.fderiv
  change fderiv ℝ (fun y ↦ (h y).comp (g y)) x u (h x v)=
    h x (fderiv ℝ g x u (h x v))+fderiv ℝ h x u (g x (h x v)) at H
  rw [hleft.fderiv_eq,(hasFDerivAt_const (ContinuousLinearMap.id ℂ F) x).fderiv] at H
  have hr := congrArg (fun L : F →L[ℂ] F ↦ L v) hright
  change g x (h x v)=v at hr
  rw [hr] at H
  exact eq_neg_of_add_eq_zero_right H.symm

theorem dual_gauge (g h : E → (F →L[ℂ] F)) {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (hleft : (fun y ↦ (h y).comp (g y)) =ᶠ[𝓝 x] (fun _ ↦ ContinuousLinearMap.id ℂ F))
    (hright : (g x).comp (h x)=ContinuousLinearMap.id ℂ F)
    (A B : OneForm E F)
    (hAB : ∀ u, fderiv ℝ g x u+(A u).comp (g x)=(g x).comp (B u)) (u : E) :
    fderiv ℝ (fun y ↦ transposeMatrix F (h y)) x u+
      (dualOneForm E F A u).comp (transposeMatrix F (h x))=
      (transposeMatrix F (h x)).comp (dualOneForm E F B u) := by
  have hd := (((transposeMatrix F).restrictScalars ℝ).hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ transposeMatrix F (h y)) x=_ at hd
  rw [hd]
  apply ContinuousLinearMap.ext
  intro ℓ
  apply ContinuousLinearMap.ext
  intro v
  change ℓ (fderiv ℝ h x u v)-ℓ (h x (A u v))= -ℓ (B u (h x v))
  rw [inverse_frame_derivative E F g h hg hh hleft hright u v,map_neg]
  have hr : g x (h x v)=v := congrArg (fun L : F →L[ℂ] F ↦ L v) hright
  have hl : h x (g x (B u (h x v)))=B u (h x v) :=
    congrArg (fun L : F →L[ℂ] F ↦ L (B u (h x v))) hleft.eq_of_nhds
  have H := congrArg (fun L : F →L[ℂ] F ↦ h x (L (h x v))) (hAB u)
  change h x (fderiv ℝ g x u (h x v)+A u (g x (h x v)))=h x (g x (B u (h x v))) at H
  rw [hr,hl,map_add] at H
  have Hℓ := congrArg ℓ H
  rw [map_add] at Hℓ
  calc
    -ℓ (h x (fderiv ℝ g x u (h x v)))-ℓ (h x (A u v))=
        -(ℓ (h x (fderiv ℝ g x u (h x v)))+ℓ (h x (A u v))) := by ring
    _= -ℓ (B u (h x v)) := congrArg Neg.neg Hℓ

end ANNS.ConnectionForms
