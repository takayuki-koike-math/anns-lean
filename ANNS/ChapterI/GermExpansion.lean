module

public import ANNS.ChapterI.GermHolomorphic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # I.9.2(i) — scalar Taylor expansions and their Cauchy product
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.HolomorphicGerm

open PowerSeries
variable {c : ℂ} {f g : ℂ → ℂ} {P Q : PowerSeries ℂ}

def term (P : PowerSeries ℂ) (z : ℂ) (n : ℕ) := z ^ n * coeff n P

def Expands (c : ℂ) (f : ℂ → ℂ) (P : PowerSeries ℂ) :=
  ∀ᶠ z in 𝓝 c, HasSum (term P (z-c)) (f z)

def series (P : PowerSeries ℂ) :=
  FormalMultilinearSeries.ofScalars ℂ (fun n ↦ coeff n P)

theorem coeff_series (n : ℕ) : (series P).coeff n = coeff n P :=
  FormalMultilinearSeries.coeff_ofScalars

theorem expands_iff : Expands c f P ↔ HasFPowerSeriesAt f (series P) c := by
  rw [hasFPowerSeriesAt_iff']
  simp only [coeff_series,smul_eq_mul]
  rfl

theorem expansion_exists (hf : AnalyticAt ℂ f c) : ∃ P,Expands c f P := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨PowerSeries.mk p.coeff,?_⟩
  unfold Expands term
  simpa only [coeff_mk,smul_eq_mul] using hasFPowerSeriesAt_iff'.mp hp

namespace Expands

theorem unique (hf : Expands c f P) (hg : Expands c g Q) (h : f =ᶠ[𝓝 c] g) : P = Q := by
  have he := (expands_iff.mp hf).eq_formalMultilinearSeries_of_eventually (expands_iff.mp hg) h
  apply PowerSeries.ext
  intro n
  rw [← coeff_series,← coeff_series (P := Q),he]

theorem determine (hf : Expands c f P) (hg : Expands c g P) : f =ᶠ[𝓝 c] g := by
  filter_upwards [hf,hg] with z h₁ h₂ using h₁.unique h₂

theorem add (hf : Expands c f P) (hg : Expands c g Q) :
    Expands c (f + g) (P + Q) := by
  filter_upwards [hf,hg] with z h₁ h₂
  convert h₁.add h₂ using 1
  funext n
  simp only [term,map_add,mul_add]

theorem term_mul (z : ℂ) (n : ℕ) : term (P * Q) z n =
    ∑ ij ∈ Finset.antidiagonal n,term P z ij.1 * term Q z ij.2 := by
  rw [term,coeff_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij,pow_add,term,term]
  ring

theorem mul (hf : Expands c f P) (hg : Expands c g Q) :
    Expands c (f * g) (P * Q) := by
  filter_upwards [hf,hg] with z h₁ h₂
  have h := summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
  simp only [Pi.mul_apply,← h₁.tsum_eq,← h₂.tsum_eq,
    h₁.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal h₂.summable h]
  convert (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum using 1
  exact funext (term_mul (P := P) (Q := Q) _)

end Expands

end ANNS.HolomorphicGerm
