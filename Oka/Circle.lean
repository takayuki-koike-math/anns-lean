module

public import Oka.Prelim

@[expose] public section
/-! Cauchy integration with compact parameters. The scalar circle functional and the
inverse-kernel argument are adapted from the Round84 analytic foundations. -/
noncomputable section
open Set Metric Complex
open scoped Topology
namespace Oka.Cauchy
attribute [local instance] Classical.propDecidable

def circleExtend {c : ℂ} {R : ℝ} (f : C(sphere c R, ℂ)) (z : ℂ) : ℂ :=
  if h : z ∈ sphere c R then f ⟨z, h⟩ else 0

@[simp] theorem circleExtend_on {c : ℂ} {R : ℝ} (f : C(sphere c R, ℂ))
    (z : ℂ) (hz : z ∈ sphere c R) : circleExtend f z = f ⟨z, hz⟩ := by
  simp only [circleExtend, dite_eq_left hz]

theorem continuousOn_circleExtend {c : ℂ} {R : ℝ} (f : C(sphere c R, ℂ)) :
    ContinuousOn (circleExtend f) (sphere c R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : sphere c R => circleExtend f z)
  have he : (fun z : sphere c R => circleExtend f z) = f :=
    funext (fun z => circleExtend_on f z z.property)
  rw [he]
  exact f.continuous

def circleFunctional (c : ℂ) (R : ℝ) (hR : 0 ≤ R) : C(sphere c R, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∮ z in C(c, R), circleExtend f z
      map_add' := by
        intro f g
        have he : circleExtend (f + g) = circleExtend f + circleExtend g := by
          funext z
          by_cases hz : z ∈ sphere c R
          · simp only [circleExtend, dite_eq_left hz, Pi.add_apply, ContinuousMap.add_apply]
          · simp only [circleExtend, dite_eq_right hz, Pi.add_apply, add_zero]
        rw [he]
        exact circleIntegral.integral_add
          ((continuousOn_circleExtend f).circleIntegrable hR)
          ((continuousOn_circleExtend g).circleIntegrable hR)
      map_smul' := by
        intro a f
        have he : circleExtend (a • f) = a • circleExtend f := by
          funext z
          by_cases hz : z ∈ sphere c R
          · simp only [circleExtend, dite_eq_left hz, Pi.smul_apply, ContinuousMap.smul_apply]
          · simp only [circleExtend, dite_eq_right hz, Pi.smul_apply, smul_zero]
        rw [he]
        exact circleIntegral.integral_smul a _ c R }
    (2 * Real.pi * R) (fun f =>
      circleIntegral.norm_integral_le_of_norm_le_const hR (fun z hz => by
        rw [circleExtend_on f z hz]
        exact ContinuousMap.norm_coe_le_norm f ⟨z, hz⟩))

theorem circleFunctional_eq (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (f : C(sphere c R, ℂ)) (g : ℂ → ℂ)
    (he : ∀ z (hz : z ∈ sphere c R), f ⟨z, hz⟩ = g z) :
    circleFunctional c R hR f = ∮ z in C(c, R), g z := by
  apply circleIntegral.integral_congr hR
  intro z hz
  exact (circleExtend_on f z hz).trans (he z hz)

end Oka.Cauchy

noncomputable section
open Set Metric Complex
namespace Oka.Cauchy
variable {T : Type} [TopologicalSpace T] [CompactSpace T]

omit [CompactSpace T] in
theorem kernelDenominator_isUnit (a : C(T, ℂ)) (w : ℂ)
    (ha : ∀ t, a t ≠ w) : IsUnit (a - w • 1) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro t
  simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one, sub_ne_zero] using ha t


omit [CompactSpace T] in
theorem kernelInverse_apply (a : C(T, ℂ)) (w : ℂ)
    (ha : ∀ t, a t ≠ w) (t : T) :
    Ring.inverse (a - w • (1 : C(T, ℂ))) t = (a t - w)⁻¹ := by
  let e : C(T, ℂ) →* ℂ :=
    { toFun := fun f => f t, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he := (kernelDenominator_isUnit a w ha).map_ringInverse e
  change Ring.inverse (a - w • (1 : C(T, ℂ))) t =
    Ring.inverse ((a - w • (1 : C(T, ℂ))) t) at he
  simpa only [Ring.inverse_eq_inv, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] using he


def integrate (T : Type) [TopologicalSpace T] [CompactSpace T]
    (c : ℂ) (r : ℝ) (hr : 0 ≤ r) : C(T × sphere c r, ℂ) →L[ℂ] C(T, ℂ) :=
  let l := circleFunctional c r hr
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => l (f.curry t), l.continuous.comp f.curry.continuous⟩
      map_add' := fun f g => ContinuousMap.ext fun t => map_add l (f.curry t) (g.curry t)
      map_smul' := fun a f => ContinuousMap.ext fun t => map_smul l a (f.curry t) }
    ‖l‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      apply l.le_opNorm_of_le
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro z
      exact f.norm_coe_le_norm (t, z))

theorem sphere_ne {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r)
    (t : sphere c r) : (t : ℂ) ≠ z := by
  intro he
  have hs : dist (t : ℂ) c = r := t.property
  rw [he] at hs
  exact (ne_of_lt hz) hs

theorem kernel_analytic (a : C(T, ℂ)) (w : ℂ)
    (ha : ∀ t, a t ≠ w) :
    AnalyticAt ℂ (fun z : ℂ => Ring.inverse (a - z • (1 : C(T, ℂ)))) w := by
  have hu : AnalyticAt ℂ Ring.inverse (a - w • (1 : C(T, ℂ))) :=
    (kernelDenominator_isUnit a w ha).unit_spec ▸
      analyticAt_inverse (𝕜 := ℂ) (kernelDenominator_isUnit a w ha).unit
  exact hu.comp_of_eq (analyticAt_const.sub (analyticAt_id.smul analyticAt_const)) rfl

end Oka.Cauchy
