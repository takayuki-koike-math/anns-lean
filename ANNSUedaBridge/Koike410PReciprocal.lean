module

public import ANNSUedaBridge.Koike410PClosure
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! # ANNS V.4.10. The reciprocal coordinate interchanges zero and infinity -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

abbrev Fibre := OnePoint ℂ

def reverse (z : Fibre) : Fibre :=
  z.elim (OnePoint.some 0)
    (fun w => if w = 0 then OnePoint.infty else OnePoint.some w⁻¹)

theorem reverse_inf : reverse OnePoint.infty = OnePoint.some 0 := rfl

theorem reverse_zero : reverse (OnePoint.some 0) = OnePoint.infty := ite_eq_left rfl

theorem reverse_of_ne {w : ℂ} (h : w ≠ 0) :
    reverse (OnePoint.some w) = OnePoint.some w⁻¹ := ite_eq_right h

theorem involutive : Involutive reverse := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact reverse_zero
  | coe w =>
    by_cases h : w = 0
    · rw [h,reverse_zero,reverse_inf]
    rw [reverse_of_ne h,reverse_of_ne (inv_ne_zero h),inv_inv]

theorem continuous_reverse : Continuous reverse := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [reverse_inf,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
    refine ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp tendsto_inv₀_cobounded).congr' ?_
    have e : ∀ᶠ z in Bornology.cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    exact e.mono fun _ hz => (reverse_of_ne hz).symm
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds,reverse_zero]
    have e := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] at e
    exact (e.comp tendsto_inv₀_nhdsNE_zero).congr'
      (eventually_mem_nhdsWithin.mono fun _ hz => (reverse_of_ne hz).symm)
  change ContinuousAt (reverse ∘ OnePoint.some) z
  refine (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)).congr_of_eventuallyEq ?_
  exact (eventually_ne_nhds h).mono fun _ e => reverse_of_ne e

def reciprocal : Fibre ≃ₜ Fibre where
  toFun := reverse
  invFun := reverse
  left_inv := involutive
  right_inv := involutive
  continuous_toFun := continuous_reverse
  continuous_invFun := continuous_reverse

end Projective

end
end ANNS.ChapterV.Affine
