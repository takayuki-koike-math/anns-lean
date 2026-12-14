module

public import ANNS.ChapterI.CarlemanSphere
public import ANNS.ChapterI.CarlemanFormContinuity
public import ANNS.ChapterI.CarlemanBendTerms

/-! # Choice of a convexification and a multiplier giving strict positivity near a noncritical level
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}

def Coercive (a : Mat n) (φ : Scalar n) (H : ℝ) (x : X n) : Prop :=
  (∀ z,size z ≤ gradForm a (flux a φ) H x z) ∧
    1 ≤ mass (flux a φ) (energy a φ) H x

theorem grad_bound_near (ha : Regular a) (hY : Smooth Y) (H : ℝ)
    (hg : ∀ z ∈ sphere (0 : X n) 1,size z < gradForm a Y H x z) :
    ∀ᶠ y in 𝓝 x,∀ z,size z ≤ gradForm a Y H y z := by
  have hh := uniform_sphere (x := x) (fun y z ↦ gradForm a Y H y z - size z)
    ((continuous_gradForm ha hY H).sub (continuous_size.comp continuous_snd))
    (fun z hz ↦ sub_pos.mpr (hg z hz))
  filter_upwards [hh] with y hy z
  by_cases hz : z = 0
  · simp [hz,gradForm,q,shear,drift,variation,size,act]
  have h := hy _ (normalize hz)
  rw [gradForm_smul,size_smul,← mul_sub] at h
  exact (sub_pos.mp (pos_of_mul_pos_right h (sq_nonneg _))).le

theorem convexify (ha : Regular a) (hpos : Positive a x)
    (hu : ContDiff ℝ ∞ u) (hx : u x = 0) (hdu : dx u x ≠ 0) :
    ∃ c H : ℝ,0 < c ∧ ∀ᶠ y in 𝓝 x,Coercive a (bend c u) H y := by
  let Y := flux a u
  have hY : Smooth Y := flux_smooth ha hu
  have hq : Continuous (q a x) := (continuous_q ha).comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (gradForm a Y (div Y x) x) :=
    (continuous_gradForm ha hY _).comp (continuous_const.prodMk continuous_id)
  obtain ⟨k,hk⟩ := large_factor (q a x) (fun z ↦ size z - gradForm a Y (div Y x) x z)
    hq (continuous_size.sub hg) hpos
  have hE : 0 < energy a u x := hpos _ hdu
  obtain ⟨c,hc⟩ := exists_gt (max 0 ((1 - along Y (energy a u) x + k*energy a u x) /
    (2*(energy a u x)^2)))
  obtain ⟨hc₀,hc₁⟩ := max_lt_iff.mp hc
  let H := op a (bend c u) x + k
  have hm : 1 < mass (flux a (bend c u)) (energy a (bend c u)) H x := by
    unfold H
    rw [mass_bend ha c k hu hx]
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * (energy a u x)^2)).mp hc₁
    unfold Y at h
    linarith
  have hgrad : ∀ z ∈ sphere (0 : X n) 1,size z < gradForm a (flux a (bend c u)) H x z := by
    intro z hz
    have h := hk z hz
    unfold Y gradForm at h
    unfold gradForm H op
    rw [shear_bend ha c hu hx,drift_bend a c hu hx]
    linarith [mul_nonneg hc₀.le (sq_nonneg (∑ i,flux a u i x * z i))]
  refine ⟨c,H,hc₀,?_⟩
  filter_upwards [grad_bound_near ha (flux_smooth ha (bend_smooth c hu)) H hgrad,
    (continuous_mass ha (bend_smooth c hu) H).continuousAt.eventually (lt_mem_nhds hm)]
    with y hy hy'
  exact ⟨hy,le_of_lt hy'⟩

end ANNS.Carleman
