module

public import ANNS.ChapterI.CylinderFormDifferential
public import ANNS.ChapterI.FormParameterIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # I.8.42: the actual integrated cochain homotopy on a cylinder

The operator is integration of contraction with the time vector. Its
smoothness and identity H(d eta)+d(H eta)=eta_b-eta_a are proved on an
arbitrary open domain containing the time cylinder, in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory
open scoped ContDiff Topology

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

theorem cylinder_parameter_smooth {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {Ω : Set (ℝ × E)} {U : Set E} {a b : ℝ} {η : (ℝ × E) → V}
    (hη : ContDiffOn ℝ ∞ η Ω) (hrect : (uIcc a b) ×ˢ U ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ L (η (z.2,z.1))) (U ×ˢ uIcc a b) :=
  L.contDiff.comp_contDiffOn (hη.comp (contDiffOn_snd.prodMk contDiffOn_fst)
    (fun _ hz ↦ hrect ⟨hz.2,hz.1⟩))

def cylinderIntegral (η : (ℝ × E) → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F)
    (a b : ℝ) (x : E) : E [⋀^Fin p]→L[ℝ] F :=
  parameterIntegral (fun y t ↦ timeContraction (η (t,y))) a b x

theorem cylinderIntegral_smooth {Ω : Set (ℝ × E)} {U : Set E} (hU : IsOpen U)
    {a b : ℝ} {η : (ℝ × E) → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hη : ContDiffOn ℝ ∞ η Ω) (hrect : (uIcc a b) ×ˢ U ⊆ Ω) :
    ContDiffOn ℝ ∞ (cylinderIntegral η a b) U :=
  parameterIntegral_smooth hU (cylinder_parameter_smooth timeContraction hη hrect)

variable [CompleteSpace F]

local instance : NormedAddCommGroup ((ℝ × E) [⋀^Fin p]→L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ ((ℝ × E) [⋀^Fin p]→L[ℝ] F) := inferInstance
local instance : NormedAddCommGroup (E [⋀^Fin p]→L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ (E [⋀^Fin p]→L[ℝ] F) := inferInstance

theorem cylinder_homotopy {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {U : Set E} (hU : IsOpen U)
    {a b : ℝ} {η : (ℝ × E) → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hη : ContDiffOn ℝ ∞ η Ω) (hrect : (uIcc a b) ×ˢ U ⊆ Ω) {x : E} (hx : x ∈ U) :
    cylinderIntegral (extDeriv η) a b x+extDeriv (cylinderIntegral η a b) x=
      horizontal (η (b,x))-horizontal (η (a,x)) := by
  have hβ := cylinder_parameter_smooth (timeContraction (E := E) (F := F) (p := p)) hη hrect
  have hδ : ContDiffOn ℝ ∞ (extDeriv η) Ω :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × E) F).contDiff.comp_contDiffOn
      (hη.fderiv_of_isOpen (m := ∞) hΩ (by simp))
  have hγ := cylinder_parameter_smooth (timeContraction (E := E) (F := F) (p := p+1)) hδ hrect
  have hiγ : IntervalIntegrable (fun t ↦ timeContraction (extDeriv η (t,x))) volume a b :=
    (hγ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht ↦ ⟨hx,ht⟩)).intervalIntegrable
  have hβ1 : ContDiffOn ℝ 1 (fun z : E × ℝ ↦ timeContraction (η (z.2,z.1)))
      (U ×ˢ uIcc a b) := hβ.of_le (by simp)
  have hiβ := parameterExterior_integrable (β := fun y t ↦ timeContraction (η (t,y))) hU hβ1 hx
  have hdη := hη.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  have hcD : ContinuousOn (fun t ↦ horizontal (fderiv ℝ η (t,x) (1,0))) (uIcc a b) :=
    (horizontal (E := E) (F := F) (p := p+1)).continuous.comp_continuousOn
      ((hdη.continuousOn.clm_apply continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) (fun _ ht ↦ hrect ⟨ht,hx⟩))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ horizontal_time_deriv
      ((hη.contDiffAt (hΩ.mem_nhds (hrect ⟨ht,hx⟩))).differentiableAt (by simp)))
    hcD.intervalIntegrable
  change (∫ t in a..b,timeContraction (extDeriv η (t,x)))+
    extDeriv (parameterIntegral (fun y t ↦ timeContraction (η (t,y))) a b) x=_
  rw [parameterIntegral_d (β := fun y t ↦ timeContraction (η (t,y))) hU hβ1 hx,
    ← intervalIntegral.integral_add hiγ hiβ]
  calc
    _=∫ t in a..b,horizontal (fderiv ℝ η (t,x) (1,0)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact cylinder_identity ((hη.contDiffAt (hΩ.mem_nhds (hrect ⟨ht,hx⟩))).differentiableAt (by simp))
    _=_ := hFTC

end ANNS.FormHomotopy
