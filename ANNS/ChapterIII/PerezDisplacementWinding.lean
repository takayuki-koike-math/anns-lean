module

public import ANNS.ChapterIII.PerezSecantWinding
public import ANNS.ChapterIII.PerezContourWinding

/-! # ANNS v1.2, III.3.27. The left half-plane factor of the external displacement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ANNS.RootContinuity.Rouche Complex

theorem left_zero {f : ℝ → ℂ} (hf : Continuous f) (he : f 1 = f 0)
    (hl : ∀ t, (f t).re < 0) : HasTurns f 0 := by
  have hs (t) : -f t ∈ slitPlane :=
    Or.inl (by rw [neg_re];exact neg_pos.mpr (hl t))
  have hw : HasTurns (fun t ↦ -f t) 0 := by
    refine ⟨fun t ↦ log (-f t),hf.neg.clog hs,by simp only [he],fun t ↦ ?_⟩
    simpa using exp_log (slitPlane_ne_zero (hs t))
  simpa only [neg_mul,one_mul,neg_neg] using
    (constant_turns (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))).mul hw

theorem displacement {a b : ℝ → ℂ} (ca : Continuous a) (cb : Continuous b)
    (ea : a 1 = a 0) (eb : b 1 = b 0) (nb : ∀ t, b t ≠ 0)
    (hl : ∀ t, (a t / b t).re < 1) (wb : HasTurns b 1) :
    HasTurns (fun t ↦ a t - b t) 1 := by
  have hw := left_zero (f := fun t ↦ a t / b t - 1)
    ((ca.div cb nb).sub continuous_const) (by simp only [ea,eb])
    (fun t ↦ by simpa only [sub_re,one_re,sub_neg] using hl t)
  have e (t) : b t * (a t / b t - 1) = a t - b t := by
    rw [mul_sub,mul_div_cancel₀ _ (nb _),mul_one]
  simpa only [e] using wb.mul hw

theorem re_lt_one {u : ℂ} (hu : ‖u‖ = 1) (hn : u ≠ 1) : u.re < 1 := by
  have hl := re_le_norm u
  rw [hu] at hl
  refine hl.lt_of_ne fun e ↦ hn ?_
  have hp := normSq_eq_norm_sq u
  rw [hu,one_pow] at hp
  apply Complex.ext
  · exact e
  rw [one_im]
  rw [normSq_apply,e] at hp
  nlinarith

end ANNS.ChapterIII.Dynamics.Perez.Periodic
