module

public import ANNS.ChapterIII.TaylorCoordinateShift
public import ANNS.ChapterIII.NormalPrimes

/-! # ANNS III.2.62. Vanishing on a coordinate hyperplane in terms of Taylor coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

open MvPolynomial

theorem mul_zero_coefficient (hP : HasFPowerSeriesAt f P 0) (hQ : HasFPowerSeriesAt g Q 0)
    (he : ∀ᶠ x in 𝓝 (0 : W ι), f x = x j * g x)
    {α : ι → ℕ} (ha : α j = 0) : coefficients P α = 0 := by
  cases hk : ∑ i, α i with
  | zero =>
    refine piece_iff.mp ?_ α hk
    intro v
    have h0 : f 0 = 0 := by simpa using he.self_of_nhds
    have hd := ray_derivative hP v 0
    simpa [ray_zero,h0] using hd.symm
  | succ k =>
    rw [← coeff_finitePoly _ (coefficients P) (mem_indices.mpr hk),
      mul_polynomial hP hQ he,coeff_X_mul']
    simp [ha]

theorem zero_on_coordinate (hP : HasFPowerSeriesAt f P 0)
    (h : ∀ α : ι → ℕ, α j = 0 → coefficients P α = 0) :
    axis j ∣ ofFun f hP.analyticAt := by
  rw [axis_divides]
  obtain ⟨r,hr⟩ := hP
  filter_upwards [Metric.eball_mem_nhds (0 : W ι) hr.r_pos] with v hv hvj
  have hs := hr.hasSum hv
  rw [zero_add] at hs
  refine hs.unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rw [← block_coefficients,block]
  apply Finset.sum_eq_zero
  intro α _
  by_cases ha : α j = 0
  · rw [h α ha,zero_mul]
  have hz : mono α v = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hvj,zero_pow ha])
  rw [hz,mul_zero]

theorem axis_division {f : W ι → ℂ} (hf : AnalyticAt ℂ f 0) (h : axis j ∣ ofFun f hf) :
    ∃ (g : W ι → ℂ) (hg : AnalyticAt ℂ g 0),
      ofFun f hf = axis j * ofFun g hg ∧ ∀ᶠ x in 𝓝 (0 : W ι), f x = x j * g x := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.representative,u.representative_analytic,by rw [germ_eq,hu],?_⟩
  change f =ᶠ[𝓝 0] param j * u.representative
  apply Germ.coe_eq.mp
  rw [Germ.coe_mul,representative_germ]
  exact congrArg Subtype.val hu

theorem hyperplane_iff (hP : HasFPowerSeriesAt f P 0) :
    axis j ∣ ofFun f hP.analyticAt ↔ ∀ α : ι → ℕ, α j = 0 → coefficients P α = 0 := by
  refine ⟨fun h ↦ ?_,zero_on_coordinate hP⟩
  obtain ⟨g,⟨Q,hQ⟩,_,he⟩ := axis_division hP.analyticAt h
  exact fun _ ha ↦ mul_zero_coefficient hP hQ he ha

end ANNS.ChapterIII.VanishingOrder
