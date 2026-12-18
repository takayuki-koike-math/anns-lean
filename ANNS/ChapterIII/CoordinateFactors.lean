module

public import ANNS.ChapterIII.NormalMonomial
public import ANNS.ChapterIII.PowerBall

/-! # ANNS III.2.63. Simultaneous coordinate division and division by the exact order in one coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable {z : ι → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder

abbrev space (ι : Type) [Fintype ι] := EuclideanSpace.equiv ι ℂ

def germ (u : (ι → ℂ) → ℂ) (hu : AnalyticAt ℂ u 0) : HolGerm (W ι) :=
  ofFun (u ∘ (space ι)) (hu.comp_of_eq ((space ι).analyticAt _) (map_zero _))

def Restriction (a : HolGerm (W ι)) (v : ι → ℂ) :=
  a.representative ((space ι).symm v)

theorem restriction_analytic (a : HolGerm (W ι)) : AnalyticAt ℂ (Restriction a) 0 :=
  a.representative_analytic.comp_of_eq ((space ι).symm.analyticAt _) (map_zero _)

theorem germ_restriction (a : HolGerm (W ι)) : germ (Restriction a) (restriction_analytic a) = a := by
  have h : Restriction a ∘ space ι = a.representative := funext fun v ↦ by simp [Restriction]
  apply Subtype.ext
  change ((Restriction a ∘ space ι : W ι → ℂ) : Germ (𝓝 (0 : W ι)) ℂ) = _
  rw [h,representative_germ]

theorem germ_eq_near (hu : AnalyticAt ℂ u 0) {a : HolGerm (W ι)} {m : W ι → ℂ}
    {p : HolGerm (W ι)} (hm : p.val = (m : Germ (𝓝 (0 : W ι)) ℂ))
    (he : germ u hu = p * a) :
    ∀ᶠ v in 𝓝 (0 : ι → ℂ), u v = m ((space ι).symm v) * Restriction a v := by
  have h : u ∘ space ι =ᶠ[𝓝 0] m * a.representative := by
    apply Germ.coe_eq.mp
    rw [Germ.coe_mul,representative_germ,← hm]
    exact congrArg Subtype.val he
  filter_upwards [(linear_tendsto_zero (space ι).symm).eventually h] with v hv
  simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,Pi.mul_apply,Restriction] using hv

theorem exact_coordinate (hu : AnalyticAt ℂ u 0) {j : ι}
    (he : emultiplicity (axis j) (germ u hu) = k) :
    ∃ g : (ι → ℂ) → ℂ, AnalyticAt ℂ g 0 ∧
      (∀ᶠ v in 𝓝 0, u v = v j ^ k * g v) ∧ ∃ᶠ v in 𝓝 0, v j = 0 ∧ g v ≠ 0 := by
  obtain ⟨b,hb⟩ := pow_dvd_iff_le_emultiplicity.mpr he.ge
  refine ⟨Restriction b,restriction_analytic b,?_,?_⟩
  · have h := germ_eq_near hu (m := (param j)^k) (by
      rw [Germ.coe_pow];rfl) hb
    exact h.mono fun v hv ↦ by simpa [Pi.pow_apply,param] using hv
  intro hd
  have h : axis j ∣ b := by
    rw [← germ_restriction b,germ,axis_divides]
    filter_upwards [(linear_tendsto_zero (space ι)).eventually hd] with v hv hvj
    exact by_contra fun hn ↦ hv ⟨hvj,hn⟩
  have hl : axis j ^ (k+1) ∣ germ u hu := by
    rw [hb,pow_succ]
    exact mul_dvd_mul_left _ h
  exact lt_irrefl _ ((next_iff.mp (pow_dvd_iff_le_emultiplicity.mp hl)).trans_eq he)

end ANNS.ChapterIII.WeightedIntegral
