module

public import ANNS.ChapterIII.PlanarRungeDerivative
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.ContinuousMap.Units

/-! # ANNS III.2, p. 518. The resolvent of the coordinate function on a compact set. -/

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

def coord (K : Set ℂ) : C(K,ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
abbrev kernel (K : Set ℂ) (z : ℂ) : C(K,ℂ) := resolvent (coord K) z

theorem spec (K : Set ℂ) : spectrum ℂ (coord K) = K := by
  rw [ContinuousMap.spectrum_eq_range]
  exact Subtype.range_val

theorem outside (hz : z ∉ K) : z ∈ resolventSet ℂ (coord K) :=
  Classical.byContradiction (show z ∉ spectrum ℂ (coord K) from by rwa [spec])

theorem inverse (hz : z ∉ K) :
    (z • (1:C(K,ℂ)) - coord K) * kernel K z = 1 := by
  rw [← Algebra.algebraMap_eq_smul_one,kernel,spectrum.resolvent_eq (outside hz)]
  exact (outside hz).unit.val_inv

theorem eval (hz : z ∉ K) (t : K) : kernel K z t = 1 / (z-t.val) := by
  have h : (z-t.val) * kernel K z t = 1 := by
    simpa [coord] using DFunLike.congr_fun (inverse hz) t
  exact (eq_div_iff (sub_ne_zero.mpr (fun e => hz (mem_of_eq_of_mem e t.property)))).mpr
    ((mul_comm _ _).trans h)

theorem scale (hz : z ∉ K) : z • kernel K z = 1 + coord K * kernel K z := by
  have h := inverse hz
  rw [sub_mul,smul_mul_assoc,one_mul] at h
  exact sub_eq_iff_eq_add.mp h

theorem outside_formula (hf : AnalyticOnNhd ℂ f K) (hz : z ∉ K) :
    divDiff hf z = f z • kernel K z - restrict hf * kernel K z := by
  ext t
  have hn : t.val ≠ z := fun e => hz (mem_of_eq_of_mem e.symm t.property)
  change dslope f z t.val = f z * kernel K z t - f t.val * kernel K z t
  rw [eval hz,dslope_of_ne _ hn,slope_def_field,← sub_mul,← neg_sub z t.val,
    ← neg_sub (f z) (f t.val),neg_div_neg_eq,mul_one_div]

variable [CompactSpace K]

theorem derivative_kernel (hz : z ∉ K) : DifferentiableAt ℂ (kernel K) z :=
  (spectrum.hasDerivAt_resolvent_const_left (outside hz)).differentiableAt

theorem scale_limit (K : Set ℂ) [CompactSpace K] :
    Tendsto (fun z : ℂ => z • kernel K z) (cocompact ℂ) (𝓝 1) := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  have h : Tendsto (kernel K) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using
      (resolvent_tendsto_cobounded (coord K) (𝕜:=ℂ))
  have hl := (tendsto_const_nhds (x:=(1:C(K,ℂ)))).add (tendsto_const_nhds.mul
    (a:=coord K) h)
  rw [mul_zero,add_zero] at hl
  exact hl.congr' (Filter.Eventually.mono hk.compl_mem_cocompact fun _ hz => (scale hz).symm)

end ANNS.ChapterIII.PlanarRunge
