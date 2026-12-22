module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Choosing a vertical direction for a nonzero real analytic germ -/

@[expose] public section

open Set Filter Metric Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k : ℕ} {f : (Fin k → ℝ) × ℝ → ℝ}

/-- Vanishing as a germ on every possible vertical line would propagate
along each radius of a ball of analyticity, forcing the whole germ to vanish. -/
theorem real_direction (hf : AnalyticAt ℝ f 0)
    (hn : ¬ ∀ᶠ x in 𝓝 (0 : (Fin k → ℝ) × ℝ), f x = 0) :
    ∃ L : ((Fin k → ℝ) × ℝ) ≃L[ℝ] ((Fin k → ℝ) × ℝ),
      ¬ ∀ᶠ t in 𝓝 (0 : ℝ), f (L (0,t)) = 0 := by
  by_contra h
  have line (L : ((Fin k → ℝ) × ℝ) ≃L[ℝ] ((Fin k → ℝ) × ℝ)) :
      ∀ᶠ t in 𝓝 (0 : ℝ), f (L (0,t)) = 0 :=
    Classical.byContradiction fun he => h ⟨L,he⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  apply hn
  filter_upwards [ball_mem_nhds (0 : (Fin k → ℝ) × ℝ) hr] with v hv
  by_cases hv0 : v = 0
  · rw [hv0]
    exact (line (ContinuousLinearEquiv.refl ℝ _)).self_of_nhds
  let e : (Fin k → ℝ) × ℝ := (0,1)
  have he : e ≠ 0 :=
    fun eq => one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.snd eq)
  let j := LinearEquiv.toSpanNonzeroSingleton ℝ _ e he
  let l := LinearEquiv.toSpanNonzeroSingleton ℝ _ v hv0
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans l)
  let L := g.toContinuousLinearEquiv
  have hL : L e = v := by
    have eq := hg (j 1)
    rw [LinearEquiv.trans_apply,j.symm_apply_apply] at eq
    change g e = v
    simpa only [j,l,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using eq.symm
  have hz : (fun t : ℝ => f (t • v)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [line L] with t ht
    have et : ((0,t) : (Fin k → ℝ) × ℝ) = t • e :=
      Prod.ext (smul_zero t : t • (0 : Fin k → ℝ) = 0).symm (mul_one t).symm
    rw [et,map_smul,hL] at ht
    exact ht
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v)) (Icc 0 1) := by
    intro t ht
    have ht' : t • v ∈ ball (0 : (Fin k → ℝ) × ℝ) r := by
      rw [mem_ball,dist_zero_right] at hv ⊢
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hv
    have hb : AnalyticAt ℝ f (t • v) := hball ht'
    have hv' : AnalyticAt ℝ (fun s : ℝ => s • v) t := analyticAt_id.smul analyticAt_const
    exact hb.comp_of_eq hv' rfl
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) hz
  simpa only [one_smul] using eq (right_mem_Icc.mpr zero_le_one)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
