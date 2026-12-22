module

public import ANNS.ChapterIII.LogNormPeriod

/-! # ANNS III.2.79. Periodic functions of the logarithm and holomorphic descent across the branch cut. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Punctured

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {x y z c : ℂ} {f g h : ℂ → ℂ}

abbrev τ : ℂ := 2 * Real.pi * I

theorem τ_ne_zero : τ ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem conj_τ : conj τ = -τ := by
  have h₂ : conj (2:ℂ) = 2 := by simpa only [ofReal_ofNat] using conj_ofReal 2
  simp [τ,h₂]

def down (g : ℂ → ℂ) : ℂ → ℂ := g ∘ log

theorem down_apply (hg : Function.Periodic g τ) {w : ℂ} (he : exp w = z) : down g z = g w := by
  have hz : z ≠ 0 := he ▸ exp_ne_zero w
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp ((exp_log hz).trans he.symm)
  change g (log z) = g w
  rw [hn]
  simpa only [zsmul_eq_mul] using hg.zsmul n w

theorem down_analytic (hg : Function.Periodic g τ) (ha : AnalyticOnNhd ℂ g univ) :
    AnalyticOnNhd ℂ (down g) domain := by
  intro x hx
  apply ((ha _ (mem_univ (branch x x))).comp (branch_analytic hx)).congr
  filter_upwards [open_domain.mem_nhds hx] with z hz
  exact (down_apply hg (branch_exp hx hz)).symm

theorem down_anti (hg : Function.Periodic g τ) (ha : ∀ z, AntiAt g z) :
    ∀ z ∈ domain, AntiAt (down g) z := by
  have hh : Function.Periodic (fun z ↦ conj (g z)) τ :=
    fun z ↦ congrArg (starRingEnd ℂ) (hg z)
  exact down_analytic hh (fun z _ ↦ ha z)

end ANNS.ChapterIII.Pluriharmonic.Punctured
