module

public import ANNS.ChapterIII.KazamaWindows

/-! # ANNS III.2.199. Solving the middle and seam equations simultaneously for the two nonconstant Laurent parts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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
variable (A : Windows a) (c : Circular U) (hu : ‖u‖ = 1)

include c hu in
theorem positive_pair (hf : ZeroPart U A.M F) (hg : ZeroPart U A.h G) :
    ∃ P Q : ℂ × ℂ → ℂ, ZeroPart U A.M P ∧ ZeroPart U A.top Q ∧
      (∀ x,Q x - P x = F x) ∧
      ∀ z ∈ annulus A.l A.h,∀ w ∈ U,Q (a*z,u*w) - P (z,w) = G (z,w) := by
  have e : ‖u⁻¹‖ = 1 := by rw [norm_inv,hu,inv_one]
  let H := (G-F) ∘ twist a⁻¹ u⁻¹
  have k : ZeroPart U A.top H :=
    (hg.sub (hf.mono A.below.le)).pull (c e) (inv_ne_zero A.nz) A.inverse_top.le
  let Q := series a⁻¹ u⁻¹ H
  have d : ZeroPart U A.top Q := series_zero c A.contraction e k
  refine ⟨Q-F,Q,(d.mono A.max_lt_top.le).sub hf,d,fun x => by simp,?_⟩
  intro z hz w hw
  have t := iterate_difference c A.contraction e k (A.shift_seam hz).2 (c hu _ hw)
  have i := nonzero hu
  change Q (a*z,u*w) - Q (a⁻¹*(a*z),u⁻¹*(u*w)) =
    (G-F) (a⁻¹*(a*z),u⁻¹*(u*w)) at t
  rw [inv_mul_cancel_left₀ A.nz,inv_mul_cancel_left₀ i,Pi.sub_apply] at t
  rw [Pi.sub_apply,sub_sub_eq_add_sub,add_sub_right_comm,t,sub_add_cancel]

include c hu in
theorem negative_pair (hf : ZeroPart U A.m⁻¹ F) (hg : ZeroPart U A.l⁻¹ G) :
    ∃ P Q : ℂ × ℂ → ℂ, ZeroPart U A.l⁻¹ P ∧ ZeroPart U A.m⁻¹ Q ∧
      (∀ x,Q x - P x = F x) ∧
      ∀ z ∈ annulus A.l A.h,∀ w ∈ U,Q ((a*z)⁻¹,u*w) - P (z⁻¹,w) = G (z⁻¹,w) := by
  let H := F ∘ twist a⁻¹ u - G
  have k : ZeroPart U A.l⁻¹ H :=
    (hf.pull (c hu) (inv_ne_zero A.nz) A.inverse_width.le).sub hg
  let P := series a⁻¹ u H
  have d : ZeroPart U A.l⁻¹ P := series_zero c A.contraction hu k
  have m : A.m⁻¹ ≤ A.l⁻¹ := (inv_le_inv₀ A.mpos A.pos).mpr A.lm.le
  refine ⟨P,P+F,d,(d.mono m).add hf,fun x => by simp,?_⟩
  intro z hz w hw
  have t := iterate_difference c A.contraction hu k
    (mem_ball_zero_iff.mp (inv_mem_disc A.pos hz.1)) hw
  change P (z⁻¹,w) - P (a⁻¹*z⁻¹,u*w) = F (a⁻¹*z⁻¹,u*w) - G (z⁻¹,w) at t
  rw [Pi.add_apply,mul_inv]
  linear_combination -t

def combine (P Q : ℂ × ℂ → ℂ) (x : ℂ × ℂ) := P x + Q (x.1⁻¹,x.2)

theorem combine_hol (hr : 0 < r) (hf : Inside U R F) (hg : Inside U r⁻¹ G) :
    Regular U r R (combine F G) := by
  apply analyticOnNhd_of_differentiableOn ((annulus_open _ _).prod U.isOpen)
  intro x hx
  have t := (hf x ⟨mem_ball_zero_iff.mpr hx.1.2,hx.2⟩).differentiableAt
  have l := (hg (x.1⁻¹,x.2) ⟨inv_mem_disc hr hx.1.1,hx.2⟩).differentiableAt
  have nz : x.1 ≠ 0 := norm_pos_iff.mp (hr.trans hx.1.1)
  exact (t.add (l.comp x (f:=fun y : ℂ × ℂ => (y.1⁻¹,y.2))
    ((differentiableAt_fst.inv nz).prodMk differentiableAt_snd))).differentiableWithinAt

end ANNS.ChapterIII.Kazama.Suspension
