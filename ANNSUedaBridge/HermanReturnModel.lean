module

public import ANNSUedaBridge.HermanReturnRigid

/-! # ANNS III.3.11. Exact change of period and the width hypotheses for the rigid chain. -/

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
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift
variable {θ x y t r C : ℝ} {n m k : ℕ} {V L W : CircleDeg1Liftˣ}
  {A : ℝ ≃o ℝ} {B : ℝ → ℝ}

def translations (θ : ℝ) (n : ℕ) := rigid (alpha θ n)

def complexTranslations (θ : ℝ) (n : ℕ) (z : ℂ) := (alpha θ n : ℂ) + z

theorem translations_chain (h : Irrational θ) : Chain θ (translations θ) := by
  refine ⟨translationNumber_translate _,fun n => ?_⟩
  unfold translations
  rw [alpha_succ]
  exact rigid_step (alpha_pos h _)

theorem height_limit (h : Irrational θ) : Tendsto (height θ) atTop atTop :=
  tendsto_atTop_mono (height_ge h) tendsto_natCast_atTop_atTop

theorem translations_estimates (h : Irrational θ) :
    Estimates (translations θ) (complexTranslations θ) (height θ) := by
  refine ⟨height_limit h,Eventually.of_forall fun n z _ => analyticAt_const.add analyticAt_id,
    Eventually.of_forall fun n x _ y _ e => add_left_cancel e,Eventually.of_forall ?_⟩
  intro n x
  rw [translations,rigid_apply,Complex.ofReal_add]
  rfl

end Herman
end
end ANNS.ChapterIII.Dynamics
