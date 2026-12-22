module

public import ANNSUedaBridge.CollarQuotient

/-! # ANNS III.3.12. Uniform realization of every normalized holomorphic map. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


theorem spiral_log_div (h : ‖z-1‖ ≤ 1/2) :
    spiral (log z / -scale) = z := by
  rw [spiral_exp,mul_div_cancel₀ _ (neg_ne_zero.mpr scale_ne),log_valid h]

theorem ScaleOK.lift (p : ScaleOK η) (d : BoundedGerm (rot A) G) (hz : 0 < z.im) :
    child η (transition A (liftError η A G) z) = G (child η z) := by
  have h := (p.estimate d (show -3 ≤ z.im by linarith)).2.2
  have hm : rot A ≠ 0 := norm_ne_zero_iff.mp (by rw [rot_norm]; norm_num)
  rw [transition,ite_eq_left hz,child,spiral_add,spiral_add,spiral_real,
    liftError,spiral_log_div h,quotient]
  have e : child η z * dslope G 0 (child η z) = G (child η z) := by
    rw [Jet.slope,d.2.1,sub_zero]
  refine Eq.trans ?_ e
  rw [child]
  field_simp

structure Realizes (η A : ℝ) (G F J : ℂ → ℂ) : Prop where
  size : ScaleOK η
  germ : BoundedGerm (rot A) G
  collar : Collar A F J
  period : Periodic F 1
  action : ∀ z : ℂ, 0 < z.im → child η (transition A F z) = G (child η z)

theorem universal_lift : ∃ η, ScaleOK η ∧ ∀ A : ℝ, 1 ≤ A →
    ∀ G : ℂ → ℂ, BoundedGerm (rot A) G → ∃ F J, Realizes η A G F J := by
  obtain ⟨b,hb,h⟩ := collar_extension
  let η := min (1/8) (b/6) / Real.exp 24
  have e : η * Real.exp 24 = min (1/8) (b/6) := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have p : ScaleOK η := ⟨by unfold η; positivity,e.trans_le (min_le_left _ _)⟩
  refine ⟨η,p,fun A hA G d => ?_⟩
  have hg : 6*(η*Real.exp 24) ≤ b := by linarith [(e.trans_le (min_le_right _ _))]
  obtain ⟨J,hJ⟩ := h A hA _ ((p.decay d).mono hg le_rfl)
  exact ⟨_,_,p,d,hJ,lift_period η A G,fun z hz => p.lift d hz⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
