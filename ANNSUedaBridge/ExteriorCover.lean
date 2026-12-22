module

public import ANNSUedaBridge.ExteriorExpBand
public import Mathlib.Analysis.Complex.Convex

/-! # ANNS III.3.11. From a round annulus to a lift on a full strip of prescribed width. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex ANNS.AnnularCauchy
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

theorem open_band_convex (r : ℝ) : Convex ℝ {z : ℂ | |z.im| < r} := by
  rw [show {z : ℂ | |z.im| < r} = {z : ℂ | -r < z.im} ∩ {z : ℂ | z.im < r} by
    ext z; change |z.im| < r ↔ -r < z.im ∧ z.im < r; exact abs_lt]
  exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

theorem RingExtension.log_lift (p : 0 < r)
    (d : RingExtension g G (Real.exp (2*Real.pi*r)))
    (q : ∀ x : ℝ, g (Circle.exp (2*Real.pi*x)) =
      Circle.exp (2*Real.pi*((V:CircleDeg1Lift) x))) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z : ℂ | |z.im| < r} ∧
      (∀ x : ℝ, H x = ((V:CircleDeg1Lift) x:ℂ)) ∧
      ∀ z : ℂ, |z.im| < r → Complex.exp ((2*Real.pi*I)*H z) =
        G (Complex.exp ((2*Real.pi*I)*z)) := by
  let U := {z : ℂ | |z.im| < r}
  let c := (2*Real.pi*I:ℂ)
  have j : c ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have m (x : ℝ) : (x:ℂ) ∈ U := by simpa [U] using p
  let _ : ContractibleSpace U := (open_band_convex r).contractibleSpace ⟨_,m 0⟩
  have a : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  let B := fun z => G (Complex.exp (c*z))
  have hol : AnalyticOnNhd ℂ B U := by
    intro z hz
    exact (d.hol _ (exp_turn_band r hz)).comp (f:=fun w => Complex.exp (c*w))
      ((analyticAt_const.mul analyticAt_id).cexp)
  apply logarithmic_lift a (isOpen_lt continuous_im.abs continuous_const)
    hol (fun z hz => d.nonzero _ (exp_turn_band r hz)) m j
  intro x
  unfold B c
  rw [ring_proj,d.trace.agrees,q,ring_proj]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
