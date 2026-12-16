module

public import ANNS.ChapterII.FrameGaugeUnit
public import ANNS.ChapterII.FrameGaugeNowhere

/-! # ANNS II.3.65, II.3.73. Every global parallel frame of a GL₁-bundle produces the required flat gauge. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (c : CousinData.Cocycle J M (FlatLinearGroup.LinearGroup 1)) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

variable (f : (forms c hc A).Frame)


def fromFrame : c.LocalFlatGauge ⊤ where
  gauge i x := (scaleUnit (coordinates c hc A (f.sec ⊤) i x))⁻¹
  locally_constant i := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have e := ((coordinates_locallyConstant c hc A (f.sec ⊤) i).comp_continuous
      (show Continuous (fun y : ↥(((⊤ : Opens M) : Set M) ∩ c.U i) ↦
        (⟨y.val,y.property.2⟩ : c.U i)) from continuous_subtypeVal.subtype_mk _))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp e x] with y hy
    exact congrArg (fun v ↦ (scaleUnit v)⁻¹) hy
  transition i j x _ hi hj := by
    have h := mt (coordinates_zero c hc A (f.sec ⊤) j x).mp (nowhere c hc A f x)
    rw [← coordinates_eq c hc A (f.sec ⊤) i j x hi hj,scaleUnit_smul _ _ h,
      mul_inv_rev, mul_assoc,inv_mul_cancel,mul_one]

theorem fromFrame_value (x : M) :
    (fromFrame c hc A f).nativeEquiv hc x (valAt c hc A (f.sec ⊤) x) = 1 := by
  let i := (c.cover x).choose
  let v := valAt c hc A (f.sec ⊤) x
  have he : coordinates c hc A (f.sec ⊤) i x = v := by
    unfold coordinates
    rw [c.transition_self i (c.cover x).choose_spec,one_smul]
  change (scaleUnit (coordinates c hc A (f.sec ⊤) i x))⁻¹ • v = (1 : Fin 1 → ℂ)
  rw [he,inv_smul_eq_iff]
  exact (scaleUnit_one v (nowhere c hc A f x)).symm

theorem frame_fromFrame : frame c hc A (fromFrame c hc A f) = f := by
  have e : (frame c hc A (fromFrame c hc A f)).sec = f.sec := by
    funext U
    apply Subtype.ext
    rw [← f.res (le_top : U ≤ ⊤)]
    apply Open.ext A
    intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    apply ((fromFrame c hc A f).nativeEquiv (F := Fin 1 → ℂ) hc x).injective
    exact (section_value c hc A _ U x hx v).trans ((fromFrame_value c hc A f x).symm.trans
      (congrArg ((fromFrame c hc A f).nativeEquiv (F := Fin 1 → ℂ) hc x)
        (restrict_at c hc A (f.sec ⊤) U hx v).symm))
  exact (show ∀ a b : (forms c hc A).Frame, a.sec = b.sec → a = b from by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ he
    cases he
    rfl) _ _ e

end ANNS.ChapterII.LocalDeRham.Gauge
