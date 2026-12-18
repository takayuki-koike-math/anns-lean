module

public import Oka.SteinDomains
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! The reciprocal homeomorphism of the Riemann sphere, including continuity at zero and at infinity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000



abbrev P := OnePoint ℂ
abbrev pole : P := OnePoint.infty
abbrev origin : P := (0 : ℂ)

def reciprocal (z : ℂ) : P := if z = 0 then pole else (↑(z⁻¹) : P)
def swap (x : P) : P := x.elim origin reciprocal

@[simp] theorem swap_pole : swap pole = origin := rfl
theorem swap_coe (z : ℂ) : swap z = reciprocal z := rfl
@[simp] theorem swap_origin : swap origin = pole := by
  change reciprocal 0 = _
  simp [reciprocal]

theorem reciprocal_ne (z : ℂ) (h : z ≠ 0) : reciprocal z = (↑(z⁻¹) : P) :=
  ite_eq_right h

theorem involution : Function.Involutive swap := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact swap_origin
  | coe z =>
    by_cases h : z = 0
    · subst z
      rw [show (↑(0 : ℂ) : P) = origin from rfl,swap_origin,swap_pole]
    rw [swap_coe,reciprocal_ne z h,swap_coe,reciprocal_ne _ (inv_ne_zero h),inv_inv]

theorem continuous_reciprocal : Continuous reciprocal := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z = 0
  · subst z
    have e : insert (0 : ℂ) ({0}ᶜ : Set ℂ) = univ := by ext x; simp [em]
    rw [← continuousWithinAt_univ,← e,continuousWithinAt_insert_self]
    change Tendsto reciprocal (𝓝[≠] (0 : ℂ)) (𝓝 (reciprocal 0))
    rw [show reciprocal 0 = pole from swap_origin]
    have ht : Tendsto ((↑) : ℂ → P) (Bornology.cobounded ℂ) (𝓝 pole) := by
      rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (ht.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (reciprocal_ne x hx).symm
  exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)).congr
    (by filter_upwards [eventually_ne_nhds h] with x hx; exact (reciprocal_ne _ hx).symm)

theorem continuous_swap : Continuous swap := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | coe z => exact OnePoint.continuousAt_coe.mpr (continuous_reciprocal.continuousAt)
  | infty =>
    rw [OnePoint.continuousAt_infty',coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    have ht : Tendsto ((↑) : ℂ → P) (𝓝 (0 : ℂ)) (𝓝 origin) :=
      OnePoint.continuous_coe.tendsto _
    refine (ht.comp tendsto_inv₀_cobounded).congr' ?_
    have he : {0}ᶜ ∈ Bornology.cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [he] with z hz
    exact (reciprocal_ne z hz).symm

def inversion : P ≃ₜ P where
  toEquiv := involution.toPerm swap
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

end Oka.Grauert.ProjectiveLine
