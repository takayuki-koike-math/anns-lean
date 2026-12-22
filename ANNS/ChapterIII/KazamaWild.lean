module

public import ANNS.ChapterIII.KazamaPowers

/-! # ANNS III.2.198. The non-Hausdorff and infinite dimensional quotient when the exponential lower bound fails -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence

def onePoint : starPlane := ⟨1,one_ne_zero⟩
def twoPoint : starPlane := ⟨2,two_ne_zero⟩
def gap : Space starPlane →L[ℂ] ℂ := eval twoPoint - eval onePoint

theorem fixed (p : stable u starPlane) (h : ‖u‖ = 1) (k : Nonresonant u)
    {f : Space starPlane} (e : operator p f = 0) (z : starPlane) :
    values starPlane f z = values starPlane f onePoint := by
  have q (y : ℂ) (hy : y ≠ 0) :
      extend (values starPlane f) (u*y) = extend (values starPlane f) y := by
    rw [extend_eq _ (p y hy),extend_eq _ (show y ∈ starPlane from hy)]
    apply sub_eq_zero.mp
    change values starPlane (operator p f) ⟨y,hy⟩ = 0
    rw [e,map_zero]
    rfl
  have t := invariant_constant h k (f:=extend (values starPlane f))
    (analytic f) q (show z.val ≠ 0 from z.property)
  rw [extend_eq _ z.property,extend_eq _ (show (1:ℂ) ∈ starPlane from one_ne_zero)] at t
  exact t

theorem gap_eq (p : stable u starPlane) (h : ‖u‖ = 1) (k : Nonresonant u)
    {f g : Space starPlane} (e : operator p f = operator p g) : gap f = gap g := by
  apply sub_eq_zero.mp
  rw [← map_sub,gap,sub_apply]
  exact sub_eq_zero.mpr (fixed p h k (f:=f-g) (by rw [map_sub,e,sub_self]) twoPoint)

theorem gap_power (hn : 0 < n) : 1 ≤ ‖gap (power n)‖ := by
  change 1 ≤ ‖(2 : ℂ)^n - (1:ℂ)^n‖
  rw [one_pow]
  have j : (2:ℝ)^1 ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hn
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_pow,norm_one,Complex.norm_ofNat]
  linarith

theorem not_closed (p : stable u starPlane) (h : ‖u‖ = 1) (k : Nonresonant u)
    (d : ¬ Bound u) : ¬ IsClosed ((operator p).range : Set (Space starPlane)) := by
  intro hs
  obtain ⟨m,hm,he⟩ := fast_subsequence d
  have t : {f | ‖gap f‖ < 1} ∈ 𝓝 (0 : Space starPlane) :=
    (isOpen_lt gap.continuous.norm continuous_const).mem_nhds (by simp)
  obtain ⟨j,f,hf,ef⟩ := ((tendsto_powers p he).eventually
    ((if_closed p hs).image_mem_nhds t)).exists
  have q : operator p f = operator p (power (m j)) := congrArg Subtype.val ef
  have r : ‖gap f‖ < 1 := hf
  rw [gap_eq p h k q] at r
  exact (not_lt_of_ge (gap_power (hm j))) r

theorem wild (p : stable u starPlane) (h : ‖u‖ = 1) (k : Nonresonant u)
    (d : ¬ Bound u) : ¬ T2Space (Coker p) ∧ ¬ FiniteDimensional ℂ (Coker p) :=
  ⟨fun a => not_closed p h k d (if_hausdorff p a),fun a => not_closed p h k d (if_finite p a)⟩

theorem phase_ne (θ : ℝ) : phase θ ≠ 0 := nonzero (phase_norm θ)

theorem wild_phase (h : Irrational θ) (d : ¬ Bound (phase θ)) :
    ¬ T2Space (Coker (stable_star (phase_ne θ))) ∧
      ¬ FiniteDimensional ℂ (Coker (stable_star (phase_ne θ))) :=
  wild _ (phase_norm θ) (regular h) d

end ANNS.ChapterIII.Kazama

