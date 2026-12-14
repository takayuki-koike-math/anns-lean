module

public import ANNS.ChapterI.CylinderHomotopyOperator

/-! # I.8.42: pullback homotopies on open Euclidean domains

The cochain homotopy is the actual integral of contraction of the pullback
by h. The theorem allows arbitrary degrees, complete real normed fibers,
and a homotopy defined only on an open neighborhood of the time cylinder.
The nontrivial flat-bundle transport and general-manifold source remain
separate from this geometric local formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function
open scoped ContDiff Topology

namespace ANNS.FormHomotopy

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℕ}

theorem horizontal_pullback_slice (h : (ℝ × E) → V)
    (η : V → V [⋀^Fin p]→L[ℝ] F) {t : ℝ} {x : E}
    (hh : DifferentiableAt ℝ h (t,x)) :
    horizontal (FormPullback.pullback h η (t,x))=
      FormPullback.pullback (fun y ↦ h (t,y)) η x := by
  have hd := hh.hasFDerivAt.comp x (slice_hasFDeriv t x)
  ext v
  simp only [horizontal_apply,FormPullback.pullback,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show fderiv ℝ (fun y ↦ h (t,y)) x=(fderiv ℝ h (t,x)).comp
    (ContinuousLinearMap.inr ℝ ℝ E) from hd.fderiv]
  rfl

def homotopyOperator (h : (ℝ × E) → V) (η : V → V [⋀^Fin (p+1)]→L[ℝ] F)
    (a b : ℝ) : E → E [⋀^Fin p]→L[ℝ] F :=
  cylinderIntegral (FormPullback.pullback h η) a b

theorem homotopyOperator_smooth {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {U : Set E} (hU : IsOpen U) {W : Set V} {a b : ℝ}
    {h : (ℝ × E) → V} {η : V → V [⋀^Fin (p+1)]→L[ℝ] F}
    (hh : ContDiffOn ℝ ∞ h Ω) (hη : ContDiffOn ℝ ∞ η W) (hm : MapsTo h Ω W)
    (hrect : (uIcc a b) ×ˢ U ⊆ Ω) :
    ContDiffOn ℝ ∞ (homotopyOperator h η a b) U :=
  cylinderIntegral_smooth hU (FormPullback.pullback_smooth h η hΩ hh hη hm) hrect

variable [CompleteSpace F]

theorem homotopy_formula {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {U : Set E} (hU : IsOpen U) {W : Set V} (hW : IsOpen W) {a b : ℝ}
    {h : (ℝ × E) → V} {η : V → V [⋀^Fin (p+1)]→L[ℝ] F}
    (hh : ContDiffOn ℝ ∞ h Ω) (hη : ContDiffOn ℝ ∞ η W) (hm : MapsTo h Ω W)
    (hrect : (uIcc a b) ×ˢ U ⊆ Ω) {x : E} (hx : x ∈ U) :
    homotopyOperator h (extDeriv η) a b x+extDeriv (homotopyOperator h η a b) x=
      FormPullback.pullback (fun y ↦ h (b,y)) η x-
      FormPullback.pullback (fun y ↦ h (a,y)) η x := by
  have hp := FormPullback.pullback_smooth h η hΩ hh hη hm
  have he := cylinder_homotopy hΩ hU hp hrect hx
  have hnat : EqOn (extDeriv (FormPullback.pullback h η)) (FormPullback.pullback h (extDeriv η)) Ω := by
    intro z hz
    exact FormPullback.pullback_extDeriv h η
      ((hη.contDiffAt (hW.mem_nhds (hm hz))).differentiableAt (by simp))
      (hh.contDiffAt (hΩ.mem_nhds hz))
  have hH : cylinderIntegral (extDeriv (FormPullback.pullback h η)) a b x=
      homotopyOperator h (extDeriv η) a b x := by
    unfold cylinderIntegral homotopyOperator parameterIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have hz : (t,x) ∈ Ω := hrect ⟨ht,hx⟩
    exact congrArg timeContraction (hnat hz)
  rw [hH,horizontal_pullback_slice h η
    ((hh.contDiffAt (hΩ.mem_nhds (hrect ⟨right_mem_uIcc,hx⟩))).differentiableAt (by simp)),
    horizontal_pullback_slice h η
    ((hh.contDiffAt (hΩ.mem_nhds (hrect ⟨left_mem_uIcc,hx⟩))).differentiableAt (by simp))] at he
  exact he

theorem homotopy_closed_primitive {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {U : Set E} (hU : IsOpen U) {W : Set V} (hW : IsOpen W) {a b : ℝ}
    {h : (ℝ × E) → V} {η : V → V [⋀^Fin (p+1)]→L[ℝ] F}
    (hh : ContDiffOn ℝ ∞ h Ω) (hη : ContDiffOn ℝ ∞ η W) (hm : MapsTo h Ω W)
    (hrect : (uIcc a b) ×ˢ U ⊆ Ω) (hclosed : EqOn (extDeriv η) 0 W)
    {x : E} (hx : x ∈ U) :
    extDeriv (homotopyOperator h η a b) x=
      FormPullback.pullback (fun y ↦ h (b,y)) η x-
      FormPullback.pullback (fun y ↦ h (a,y)) η x := by
  have he := homotopy_formula hΩ hU hW hh hη hm hrect hx
  have hz : homotopyOperator h (extDeriv η) a b x=0 := by
    change (∫ t in a..b,timeContraction (FormPullback.pullback h (extDeriv η) (t,x)))=0
    calc
      _=∫ _t in a..b,(0 : E [⋀^Fin (p+1)]→L[ℝ] F) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hz : (t,x) ∈ Ω := hrect ⟨ht,hx⟩
        simp only [FormPullback.pullback,hclosed (hm hz),Pi.zero_apply]
        change timeContraction ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (fderiv ℝ h (t,x))) (0 : V [⋀^Fin (p+2)]→L[ℝ] F))=0
        simp only [map_zero]
      _=0 := by simp
  simpa only [hz,zero_add] using he

end ANNS.FormHomotopy
