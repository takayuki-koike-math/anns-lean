module

public import ANNS.ChapterIII.KazamaIteration

/-! # ANNS III.2.199. Radii of the covering annuli, rotation-stable discs and substitutions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

/-- Radii in multiplicative coordinates.  The seam and middle intervals
are (l,h) and (m,M).  This also allows nonsymmetric choices. -/
structure Windows (a : ℂ) where
  l : ℝ
  h : ℝ
  m : ℝ
  M : ℝ
  pos : 0 < l
  seam : l < h
  gap : h < m
  middle : m < M
  width : M < ‖a‖*l

theorem windows_exist (e : 1 < ‖a‖) : Nonempty (Windows a) := by
  obtain ⟨m,i,j⟩ := exists_between e
  obtain ⟨h,b,c⟩ := exists_between i
  obtain ⟨M,f,g⟩ := exists_between j
  exact ⟨⟨1,h,m,M,zero_lt_one,b,c,f,by rwa [mul_one]⟩⟩

namespace Windows
variable (A : Windows a)
def top : ℝ := ‖a‖*A.h
theorem hpos : 0 < A.h := A.pos.trans A.seam
theorem mpos : 0 < A.m := A.hpos.trans A.gap
theorem Mpos : 0 < A.M := A.mpos.trans A.middle
theorem below : A.h < A.M := A.gap.trans A.middle
theorem lm : A.l < A.m := A.seam.trans A.gap
include A in
theorem large : 1 < ‖a‖ := by
  have e := (A.lm.trans A.middle).trans A.width
  exact lt_of_mul_lt_mul_right (by rw [one_mul];exact e) A.pos.le
include A in
theorem amp : 0 < ‖a‖ := zero_lt_one.trans A.large
include A in
theorem nz : a ≠ 0 := norm_pos_iff.mp A.amp
include A in
theorem contraction : ‖a⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ A.large
theorem max_lt_top : A.M < A.top :=
  A.width.trans (mul_lt_mul_of_pos_left A.seam A.amp)
theorem first : A.l < A.M := A.seam.trans A.below
theorem second : A.m < A.top := A.middle.trans A.max_lt_top
theorem top_pos : 0 < A.top := A.Mpos.trans A.max_lt_top
theorem shift_seam (hz : z ∈ annulus A.l A.h) : a*z ∈ annulus A.m A.top := by
  rw [annulus,mem_ofPred_eq,norm_mul]
  exact ⟨(A.middle.trans A.width).trans (mul_lt_mul_of_pos_left hz.1 A.amp),
    mul_lt_mul_of_pos_left hz.2 A.amp⟩

theorem inverse_width : ‖a⁻¹‖ * A.l⁻¹ < A.m⁻¹ := by
  rw [norm_inv,← mul_inv]
  exact (inv_lt_inv₀ (mul_pos A.amp A.pos) A.mpos).mpr (A.middle.trans A.width)

theorem inverse_top : ‖a⁻¹‖ * A.top = A.h := by
  rw [norm_inv,top,inv_mul_cancel_left₀ A.amp.ne']

end Windows

def twist (a u : ℂ) (v : ℂ × ℂ) := (a*v.1,u*v.2)

theorem twist_diff (a u : ℂ) (v : ℂ × ℂ) : DifferentiableAt ℂ (twist a u) v :=
  ((differentiableAt_const a).mul differentiableAt_fst).prodMk
    ((differentiableAt_const u).mul differentiableAt_snd)

theorem preimage_lt (ha : a ≠ 0) (e : ‖a‖ * t ≤ s) (hz : ‖z‖ < t) :
    ‖a*z‖ < s := by rw [norm_mul];exact (mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr ha)).trans_le e

theorem ZeroPart.pull (hf : ZeroPart U R F) (p : stable u U) (ha : a ≠ 0)
    (h : ‖a‖*t ≤ R) : ZeroPart U t (F ∘ twist a u) := by
  constructor
  · refine analyticOnNhd_of_differentiableOn (isOpen_ball.prod U.isOpen)
      (hf.1.differentiableOn.comp (fun x _ => (twist_diff a u x).differentiableWithinAt) ?_)
    exact fun x hx => ⟨mem_ball_zero_iff.mpr (preimage_lt ha h (mem_ball_zero_iff.mp hx.1)),
      p _ hx.2⟩
  intro v hv
  change F (a*0,u*v) = 0
  rw [mul_zero,hf.2 _ (p _ hv)]

theorem ZeroPart.mono (hf : ZeroPart U R F) (h : t ≤ R) : ZeroPart U t F :=
  ⟨hf.1.mono (Set.prod_mono (ball_subset_ball h) Subset.rfl),hf.2⟩

theorem ZeroPart.sub (hf : ZeroPart U R F) (hg : ZeroPart U R G) :
    ZeroPart U R (F-G) :=
  ⟨hf.1.sub hg.1,fun w hw => by rw [Pi.sub_apply,hf.2 _ hw,hg.2 _ hw,sub_self]⟩

theorem ZeroPart.add (hf : ZeroPart U R F) (hg : ZeroPart U R G) :
    ZeroPart U R (F+G) :=
  ⟨hf.1.add hg.1,fun w hw => by rw [Pi.add_apply,hf.2 _ hw,hg.2 _ hw,add_zero]⟩

end ANNS.ChapterIII.Kazama.Suspension

