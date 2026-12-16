module

public import ANNS.ChapterIII.HardyDisc
public import Oka.Slope
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # ANNS III.1.24. Taylor coefficients, the finite sum and the shifted tail -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical

open Oka.Preparation

def divided (f : W Unit → ℂ) (k : ℕ) (w : W Unit) : ℂ :=
  ((Function.swap dslope (0 : ℂ))^[k] (f ∘ line)) (line.symm w)

def taylor (f : W Unit → ℂ) (k : ℕ) := divided f k 0

theorem taylor_coeff {f : W Unit → ℂ} {P : FormalMultilinearSeries ℂ (W Unit) ℂ}
    (hP : HasFPowerSeriesAt f P 0) (k : ℕ) :
    taylor f k = coefficients P (fun _ ↦ k) := by
  let L := line.toContinuousLinearEquiv.toContinuousLinearMap
  have hh := HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0)
    (f := f) (pf := P) (by rwa [map_zero])
  have ht := (hh.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,zero_add] at ht
  rw [taylor,divided,map_zero]
  refine ht.symm.trans ?_
  change (P k) (fun _ ↦ line 1) = _
  rw [← block_coefficients,block_one,LinearIsometryEquiv.symm_apply_apply,one_pow,mul_one]

theorem taylor_divided (f : W Unit → ℂ) (n k : ℕ) :
    taylor (divided f n) k = taylor f (k+n) := by
  have h : divided f n ∘ line = (Function.swap dslope (0 : ℂ))^[n] (f ∘ line) := by
    funext z
    rw [Function.comp_apply,divided,LinearIsometryEquiv.symm_apply_apply]
  rw [taylor,divided,h,taylor,divided,Function.iterate_add_apply]

variable {E : Type}

def inLine (f : E × W Unit → ℂ) (p : E × ℂ) := f (p.1,line p.2)
def tail (f : E × W Unit → ℂ) (n : ℕ) (p : E × W Unit) :=
  divided (fun w ↦ f (p.1,w)) n p.2

def partialSum (f : E × W Unit → ℂ) (n : ℕ) (p : E × W Unit) :=
  ∑ k ∈ Finset.range n, taylor (fun w ↦ f (p.1,w)) k * (line.symm p.2)^k

theorem tail_eq (f : E × W Unit → ℂ) (n : ℕ) (p : E × W Unit) :
    tail f n p = (ySlope^[n] (inLine f)) (p.1,line.symm p.2) := by
  exact (congrFun (iterate_ySlope_slice n (inLine f) p.1) (line.symm p.2)).symm

theorem decomposition (f : E × W Unit → ℂ) (n : ℕ) (p : E × W Unit) :
    f p = partialSum f n p + (line.symm p.2)^n * tail f n p := by
  have h (k : ℕ) : (ySlope^[k] (inLine f)) (p.1,0) = taylor (fun w ↦ f (p.1,w)) k := by
    simpa only [map_zero,tail,taylor] using (tail_eq f k (p.1,0)).symm
  have ht := finite_taylor_identity (inLine f) n (p.1,line.symm p.2)
  simp only [h] at ht
  rw [tail_eq]
  exact (show f p = inLine f (p.1,line.symm p.2) by simp [inLine]).trans ht

theorem partialSum_truncation {f : E × W Unit → ℂ} (n : ℕ) (z : E)
    {P : FormalMultilinearSeries ℂ (W Unit) ℂ}
    (hP : HasFPowerSeriesAt (fun w ↦ f (z,w)) P 0) :
    (fun w ↦ partialSum f n (z,w)) = truncation (coefficients P) (Finset.range n) := by
  funext w
  simp only [partialSum,truncation,block_one,taylor_coeff hP]

end ANNS.ChapterIII.Hardy
