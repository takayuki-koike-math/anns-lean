module

public import ANNS.ChapterIII.QuadraticContact

/-! # ANNS §2.10. Analytic discs forced by an upper test of the logarithmic distance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real Comparison
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}

theorem shifted_bound {u : H n} (a : ‖u‖ = depth Ω (L z)) (i : L z ∈ Ω)
    (j : L w ∈ Ω) (h : barrier Ω (L w) + (g w).re + ε * ‖w-z‖^2 ≤
      barrier Ω (L z) + (g z).re) :
    ‖shift u g z w‖ + ε * ‖w-z‖^2 * ‖shift u g z w‖ ≤ depth Ω (L w) := by
  rw [add_comm,← add_one_mul]
  apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)).trans
  rw [shift,norm_smul,Complex.norm_exp,Complex.sub_re,a,
    ← Real.exp_log (depth_pos i),← Real.exp_add,← Real.exp_add]
  apply (Real.le_log_iff_exp_le (depth_pos j)).mp
  unfold barrier at h
  linarith

theorem contact_of_test (o : (Ω : Set (H n))ᶜ.Nonempty)
    (a : AnalyticAt ℂ L z) (i : L z ∈ Ω) (k : AnalyticAt ℂ g z) (e : 0 < ε)
    (h : ∀ᶠ w in 𝓝 z, barrier Ω (L w) + (g w).re + ε * ‖w-z‖^2 ≤
      barrier Ω (L z) + (g z).re) :
    ∃ F, Contact Ω z F := by
  obtain ⟨p,t,c⟩ := Ω.isOpen.isClosed_compl.exists_infDist_eq_dist o (L z)
  let u := p - L z
  have d : ‖u‖ = depth Ω (L z) := by
    rw [depth,ite_eq_left o,c,dist_comm,dist_eq_norm]
  have l := d.trans_gt (depth_pos i)
  let D := shift u g z
  have b : AnalyticAt ℂ D z := shift_analytic k _
  have q (w) := shift_positive l g z w
  have m : ∀ᶠ w in 𝓝 z, ‖D w‖ + ε * ‖w-z‖^2 * ‖D w‖ ≤ depth Ω (L w) := by
    filter_upwards [a.continuousAt.eventually (Ω.isOpen.eventually_mem i),h] with w j hw
    exact shifted_bound d i j hw
  refine ⟨L + D,?_,a.add b,?_,?_⟩
  · simpa [D,u,shift_here,add_comm (L z)] using t
  · refine ⟨ε * (‖D z‖/2),mul_pos e (half_pos (q z)),?_⟩
    filter_upwards [m,b.continuousAt.norm.eventually
      (lt_mem_nhds (show ‖D z‖/2 < ‖D z‖ from half_lt_self (q z)))] with w hw j
    intro y hy
    apply interior_ball Ω (L w)
    apply mem_ball.mpr
    have p := dist_triangle y (L w + D w) (L w)
    have r : dist (L w + D w) (L w) = ‖D w‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    rw [r] at p
    have u : dist y (L w + D w) < ε * (‖D z‖/2) * ‖w-z‖^2 := hy
    have v := mul_le_mul_of_nonneg_left (show ‖D z‖/2 < ‖D w‖ from j).le
      (mul_nonneg e.le (sq_nonneg ‖w-z‖))
    linarith
  · refine ⟨-D,1,b.neg,one_pos,?_⟩
    filter_upwards [m] with w hw
    have v := mul_nonneg (mul_nonneg e.le (sq_nonneg ‖w-z‖)) (norm_nonneg (D w))
    exact shrink_inside (D w) (q w) (by linarith)

theorem NoContact.psh (h : NoContact Ω) : Psh Ω (Plane.ofReal (barrier Ω)) := by
  rcases (Ω : Set (H n))ᶜ.eq_empty_or_nonempty with b|b
  · apply (Plurisubharmonic.constant (Ω : Set (H n)) ((0 : ℝ) : WithBot ℝ)).congr Ω.isOpen
    intro x _
    simp [barrier,depth,b,Plane.ofReal]
  apply Comparison.plurisubharmonic Ω.isOpen (barrier_continuous Ω)
  intro a v _ z i g k ε e j
  have m : AnalyticAt ℂ (line a v) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  obtain ⟨_,q⟩ := contact_of_test b m i k e j
  exact h q

end ANNS.ChapterIII.Cartan.Boundary
