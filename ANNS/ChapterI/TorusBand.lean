module

public import ANNS.ChapterI.TorusDiskLevels

/-! # I.8.11. The band between saddle levels -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open Real

def latitude (x : torus) : Circle :=
  unitPair _ _ ((meridian_iff x.val).mp x.property)

theorem continuous_latitude : Continuous latitude := by
  apply Continuous.subtype_mk
  change Continuous (fun x : torus ↦ (⟨radial x.val - 2,x.val.2.2⟩ : ℂ))
  have he : (fun x : torus ↦ (⟨radial x.val - 2,x.val.2.2⟩ : ℂ)) =
      (fun x : torus ↦ ((radial x.val - 2:ℝ) : ℂ) + x.val.2.2 * Complex.I) := by
    funext x; apply Complex.ext <;> simp
  rw [he]
  have := continuous_radial
  fun_prop

def major (b : Circle) : ℝ := 2+(b:ℂ).re

theorem major_ge (b : Circle) : 1 ≤ major b := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective b
  rw [major,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  linarith [neg_one_le_cos t]

theorem major_latitude (x : torus) : major (latitude x) = radial x.val := by
  change 2 + (radial x.val - 2) = _
  ring

def band (c : ℝ) (b : Circle) (t : ℝ) :=
  rebuild (major b) (t * √(major b + c)) (b:ℂ).im

variable {c : ℝ}

theorem band_bounds (b : Circle) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1)
    (lo : -1 < c) (hi : c < 1) :
    (t * √(major b + c))^2 ≤ major b + c ∧
    (t * √(major b + c))^2 < 2*major b := by
  have hr := major_ge b
  have hp : 0 < major b + c := by linarith
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  rw [mul_pow,sq_sqrt hp.le]
  constructor <;> nlinarith

theorem band_mem (lo : -1 < c) (hi : c < 1)
    (b : Circle) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    band c b t ∈ closedLevel c := by
  obtain ⟨hu,hv⟩ := band_bounds b ht lo hi
  have hr : 0 ≤ major b := by linarith [major_ge b]
  constructor
  · rw [meridian_iff,band,radial_rebuild hr hv.le]
    change (major b-2)^2 + (b:ℂ).im^2 = 1
    obtain ⟨u,rfl⟩ := Circle.exp_surjective b
    simp [major,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  · exact sub_le_iff_le_add'.mpr hu

def offset (c : ℝ) (x : Space) := along x / √(radial x+c)

theorem band_recover (lo : -1 < c) (hi : c < 1)
    (b : Circle) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    latitude ⟨band c b t,(band_mem lo hi b ht).1⟩ = b ∧ offset c (band c b t) = t := by
  have hv := (band_bounds b ht lo hi).2
  have hr := major_ge b
  have hr' : 0 ≤ major b := by linarith
  constructor
  · apply Circle.ext
    apply Complex.ext
    · change radial (band c b t) - 2 = (b:ℂ).re
      rw [band,radial_rebuild hr' hv.le,major]
      ring
    · rfl
  · rw [offset,band,along_rebuild hr' hv,radial_rebuild hr' hv.le,mul_div_cancel_right₀ _
      (sqrt_pos_of_pos (by linarith : 0 < major b+c)).ne']

end ANNS.TorusHeight
