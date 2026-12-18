module

public import Oka.LaurentDifference

/-! Regularity of the complementary projection in the inverse coordinate, including its centre. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Oka.Grauert.Laurent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric Complex
variable {r R : ℝ} {f : ℂ → ℂ} {z w : ℂ}


open Oka.Cauchy

def negative (f : ℂ → ℂ) (u : ℂ) := if u = 0 then 0 else f u⁻¹ - positive f u⁻¹

theorem exterior (hu : ‖z‖ < 1) (hne : z ≠ 0) : 1 < ‖z⁻¹‖ := by
  rw [norm_inv]
  exact one_lt_inv₀ (norm_pos_iff.mpr hne) |>.mpr hu

theorem rational (hw : w ≠ 0) (hz : z ≠ 0) :
    -(z * (w⁻¹ * (w⁻¹ - z)⁻¹)) = (w-z⁻¹)⁻¹ := by
  apply inv_injective
  rw [inv_neg,mul_inv,mul_inv,inv_inv,inv_inv,inv_inv]
  field_simp
  ring

theorem OnPunctured.at_infty (hf : OnPunctured f) : AnalyticAt ℂ (negative f) 0 := by
  let T := sphere (0 : ℂ) 1
  have hn (t : T) : ‖(t : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp t.property
  have h0 (t : T) : (t : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact one_pos)
  let a : C(T,ℂ) := ⟨fun t => (t : ℂ)⁻¹,continuous_subtypeVal.inv₀ h0⟩
  let g : C(T,ℂ) := ⟨fun t => f t,continuousOn_iff_continuous_domRestrict.mp
    (hf.on_sphere one_pos)⟩
  let L := circleFunctional 0 1 zero_le_one
  have he (u : ℂ) (hu : ‖u‖ < 1) (t : T) : a t ≠ u := by
    intro e
    apply hu.ne
    rw [← e]
    change ‖(t : ℂ)⁻¹‖ = 1
    rw [norm_inv,hn,inv_one]
  let k (u : ℂ) := a * Ring.inverse (a - u • (1 : C(T,ℂ))) * g
  let G (u : ℂ) := scale⁻¹ * L (u • k u)
  have ha : AnalyticAt ℂ k 0 :=
    (analyticAt_const.mul (kernel_analytic a 0 (he 0 (by simp)))).mul analyticAt_const
  have hg : AnalyticAt ℂ G 0 :=
    analyticAt_const.mul ((L.analyticAt _).comp_of_eq (analyticAt_id.smul ha) rfl)
  apply hg.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with u hu
  have hs := mem_ball_zero_iff.mp hu
  by_cases hx : u = 0
  · simp [hx,G,negative]
  have ei : L (-(u • k u)) = contour f 1 u⁻¹ := by
    apply circleFunctional_eq
    intro w hw
    let t : T := ⟨w,hw⟩
    change -(u * (a t * Ring.inverse (a - u • (1 : C(T,ℂ))) t * f w)) = _
    rw [kernelInverse_apply _ _ (he u hs), ← mul_assoc, ← neg_mul]
    exact congrArg (· * f w) (rational (h0 t) hx)
  unfold negative G
  rw [ite_eq_right hx,hf.residual one_pos (exterior hs hx),← ei,map_neg,mul_neg,neg_neg]


theorem OnPunctured.negative_analytic (hf : OnPunctured f) (z : ℂ) :
    AnalyticAt ℂ (negative f) z := by
  by_cases h : z = 0
  · exact h.symm ▸ hf.at_infty
  apply ((hf z⁻¹ (inv_ne_zero h)).sub (hf.positive_analytic z⁻¹)
    |>.comp (analyticAt_id.inv h)).congr
  filter_upwards [eventually_ne_nhds h] with w hw
  symm
  exact ite_eq_right hw

theorem decompose (f : ℂ → ℂ) (hz : z ≠ 0) :
    f z = positive f z + negative f z⁻¹ := by
  unfold negative
  rw [ite_eq_right (inv_ne_zero hz),inv_inv,add_sub_cancel]

/-- Normalized Laurent splitting without an assumption on the singularity
at zero or infinity. In particular both may be essential. -/
theorem split (hf : OnPunctured f) :
    ∃ g h : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ (∀ z, AnalyticAt ℂ h z) ∧
      h 0 = 0 ∧ ∀ z, z ≠ 0 → f z = g z + h z⁻¹ :=
  ⟨_,_,hf.positive_analytic,hf.negative_analytic,by simp [negative],fun _ => decompose f⟩

end Oka.Grauert.Laurent
