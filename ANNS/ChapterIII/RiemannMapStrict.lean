module

public import ANNS.ChapterIII.RiemannMapInvolution

/-! # ANNS III.2.176. Strict Schwarz inequality for the factor through a square. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem strict_schwarz (hf : AnalyticOnNhd ℂ f unit) (hm : MapsTo f unit unit)
    (h₀ : f 0 = 0) (hi : ¬InjOn f unit) (hz : z ∈ unit) (hn : f z ≠ 0) :
    ‖f z‖ < ‖z‖ := by
  have hmap : MapsTo f unit (closedBall 0 1) := hm.mono_right ball_subset_closedBall
  refine lt_of_le_of_ne (Complex.norm_le_norm_of_mapsTo_ball hf.differentiableOn
    hmap h₀ (inside.mp hz)) ?_
  intro he
  have hd : z ≠ 0 := fun h => hn (h ▸ h₀)
  have hh : ‖dslope f 0 z‖ = (1:ℝ)/1 := by
    rw [dslope_of_ne _ hd,slope_def_field,h₀,sub_zero,sub_zero,norm_div,he,
      div_self (norm_ne_zero_iff.mpr hd),one_div,inv_one]
  have h' : MapsTo f unit (closedBall (f 0) 1) := h₀.symm ▸ hmap
  have e := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
    hf.differentiableOn h' hz hh
  have he' : dslope f 0 z ≠ 0 := norm_ne_zero_iff.mp (by rw [hh];norm_num)
  apply hi
  intro u hu v hv huv
  rw [e hu,e hv] at huv
  simp only [sub_zero,add_right_inj,smul_eq_mul] at huv
  exact mul_right_cancel₀ he' huv

def fold (a b z : ℂ) := flip a ((flip b z)^2)

theorem square_mem (hz : z ∈ unit) : z^2 ∈ unit := by
  rw [inside,norm_pow]
  nlinarith [inside.mp hz,norm_nonneg z]

theorem fold_analytic (ha : a ∈ unit) (hb : b ∈ unit) : AnalyticOnNhd ℂ (fold a b) unit :=
  fun x hx => (flip_analytic ha _ (square_mem (flip_mem hb hx))).comp (f:=fun y => (flip b y)^2)
    ((flip_analytic hb x hx).pow 2)

theorem fold_maps (ha : a ∈ unit) (hb : b ∈ unit) : MapsTo (fold a b) unit unit :=
  fun _ hx => flip_mem ha (square_mem (flip_mem hb hx))

theorem fold_collision (a : ℂ) (hb : b ∈ unit) : ¬InjOn (fold a b) unit := by
  have hx : (1/2:ℂ) ∈ unit := inside.mpr (by norm_num [norm_div])
  have hy : -(1/2:ℂ) ∈ unit := inside.mpr (by rw [norm_neg]; exact inside.mp hx)
  intro h
  have he : fold a b (flip b (1/2)) = fold a b (flip b (-(1/2))) := by
    rw [fold,fold,flip_flip hb hx,flip_flip hb hy,neg_sq]
  have e := flip_inj hb hx hy (h (flip_mem hb hx) (flip_mem hb hy) he)
  norm_num at e

end ANNS.ChapterIII.Uniformization
