module

public import ANNS.ChapterIII.RungeEntireAlgebra
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # ANNS III.2, p. 518. A divided-difference identity at and off the diagonal. -/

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
open scoped ContinuousMap
namespace ANNS.ChapterIII.PlanarRunge

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {K : Set ℂ} {c : ℂ}

theorem divided (f : ℂ → ℂ) (a z t : ℂ) :
    (t-z) * (dslope f z t - dslope f a t) =
      (t-z) * ((z-a) * dslope (dslope f a) z t) := by
  have h (g : ℂ → ℂ) (p q : ℂ) : (q-p) * dslope g p q = g q - g p :=
    sub_smul_dslope g p q
  linear_combination h f z t - h f a t + h f a z - (z-a) * h (dslope f a) z t

theorem second (ht : AnalyticAt ℂ f w) (a z : ℂ) :
    dslope f z w - dslope f a w = (z-a) * dslope (dslope f a) z w := by
  have h : (fun t => dslope f z t - dslope f a t) =ᶠ[𝓝[≠] w]
      fun t => (z-a) * dslope (dslope f a) z t := by
    have he : ∀ᶠ t in 𝓝[≠] w,t ≠ z := by
      by_cases h : w = z
      · subst w
        exact eventually_mem_nhdsWithin
      exact (isOpen_ne.eventually_mem h).filter_mono nhdsWithin_le_nhds
    exact he.mono fun t hn => mul_left_cancel₀ (sub_ne_zero.mpr hn) (divided f a z t)
  exact tendsto_nhds_unique
    (((ht.dslope z).continuousAt.sub (ht.dslope a).continuousAt).continuousWithinAt
      (s:={w}ᶜ) |>.tendsto.congr' h)
    ((continuousAt_const.mul ((ht.dslope a).dslope z).continuousAt).continuousWithinAt)

def restrict (hf : AnalyticOnNhd ℂ f K) : C(K,ℂ) :=
  ⟨fun t => f t.val, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩

def divDiff (hf : AnalyticOnNhd ℂ f K) (z : ℂ) : C(K,ℂ) :=
  restrict (f:=dslope f z) (fun t ht => (hf t ht).dslope z)

theorem increment (hf : AnalyticOnNhd ℂ f K) (a z : ℂ) :
    divDiff hf z - divDiff hf a = (z-a) •
      divDiff (f:=dslope f a) (fun t ht => (hf t ht).dslope a) z :=
  ContinuousMap.ext fun t => second (hf _ t.property) a z

end ANNS.ChapterIII.PlanarRunge
