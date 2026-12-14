module

public import ANNS.ChapterI.RadialHarmonic

/-! # I.8.66. The logarithmic and Newtonian poles in every dimension at least two. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

open InnerProductSpace
open scoped InnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def profile (n : ℕ) (s : ℝ) := if n=2 then -Real.log s else s^((1:ℝ)-n/2)

theorem profile_two {n : ℕ} (hn : n=2) : profile n= -Real.log := by
  funext s
  simp [profile,hn]

theorem profile_higher {n : ℕ} (hn : n ≠ 2) :
    profile n=(fun s : ℝ ↦ s^((1:ℝ)-n/2)) := by
  funext s
  simp [profile,hn]

theorem profile_smooth (n : ℕ) : ContDiffOn ℝ ∞ (profile n) (Ioi 0) := by
  have hl : ContDiffOn ℝ ∞ Real.log (Ioi 0) := Real.contDiffOn_log.mono
    (fun _ h ↦ (show (0:ℝ) < _ from h).ne')
  by_cases hn : n=2
  · rw [profile_two hn]
    exact hl.neg
  apply (Real.contDiff_exp.comp_contDiffOn (hl.mul (contDiffOn_const (c:=(1:ℝ)-n/2)))).congr
  intro x hx
  simp only [profile,ite_eq_right hn,Real.rpow_def_of_pos hx,Function.comp_apply]

theorem profile_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (profile n) (𝓝[>] 0) atTop := by
  by_cases he : n=2
  · rw [profile_two he]
    simpa only [Pi.neg_def,mul_neg_one] using
      Real.tendsto_log_nhdsGT_zero.atBot_mul_const_of_neg (show (-1:ℝ)<0 by norm_num)
  have hm : (1:ℝ)-n/2 < 0 := by
    have h : 2 < (n:ℝ) := by exact_mod_cast lt_of_le_of_ne hn (Ne.symm he)
    linarith
  apply (Real.tendsto_exp_atTop.comp (Real.tendsto_log_nhdsGT_zero.atBot_mul_const_of_neg hm)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [profile,ite_eq_right he,Real.rpow_def_of_pos hs,Function.comp_apply]

variable [FiniteDimensional ℝ E]

def pole (a : E) := profile (Module.finrank ℝ E) ∘ radius a

omit [FiniteDimensional ℝ E] in
theorem pole_smooth {x a : E} (hx : x ≠ a) : ContDiffAt ℝ ∞ (pole a) x :=
  ((profile_smooth _).contDiffAt (isOpen_Ioi.mem_nhds
    (radius_positive hx))).comp x (radius_smooth a).contDiffAt

theorem pole_harmonic {x a : E} (hx : x ≠ a) : HarmonicAt (pole a) x := by
  let n := Module.finrank ℝ E
  by_cases hn : n=2
  · apply radial_harmonic (g:=profile n) (g':=fun s ↦ -s⁻¹)
      (g'':=fun s ↦ -(-1/s^2)) (profile_smooth n) _ _ _ hx
    · intro s hs
      rw [profile_two hn]
      exact (Real.hasDerivAt_log hs.ne').neg
    · intro s hs
      exact ((hasDerivAt_id' s).inv hs.ne').neg
    · intro s hs
      change 4*(-(-1/s^2))*s+2*(-s⁻¹)*(n:ℝ)=0
      rw [hn]
      push_cast
      field_simp
      ring
  let p := (1:ℝ)-n/2
  apply radial_harmonic (g:=profile n) (g':=fun s ↦ p*s^(p-1))
    (g'':=fun s ↦ p*((p-1)*s^(p-1-1))) (profile_smooth n) _ _ _ hx
  · intro s hs
    rw [profile_higher hn]
    exact Real.hasDerivAt_rpow_const (p:=p) (Or.inl hs.ne')
  · intro s hs
    exact (Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hs.ne')).const_mul p
  · intro s hs
    rw [Real.rpow_sub_one hs.ne' (p-1)]
    change 4*(p*((p-1)*(s^(p-1)/s)))*s+2*(p*s^(p-1))*(n:ℝ)=0
    field_simp
    unfold p
    ring

end ANNS.HarmonicGraph
