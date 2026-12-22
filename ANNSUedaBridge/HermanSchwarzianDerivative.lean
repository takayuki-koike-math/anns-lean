module

public import ANNSUedaBridge.HermanLevelsControl

/-! # ANNS III.3.11. Nonlinearity and Schwarzian for positive real analytic derivatives. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
variable {f g : ℝ → ℝ} {K : ℝ}
def nonlinearity (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x / deriv f x

def schwarzian (f : ℝ → ℝ) (x : ℝ) :=
  deriv (nonlinearity f) x - (nonlinearity f x)^2 / 2

structure PositiveAnalytic (f : ℝ → ℝ) : Prop where
  hol : ∀ x, AnalyticAt ℝ f x
  pos : ∀ x, 0 < deriv f x

theorem PositiveAnalytic.reg (p : PositiveAnalytic f) (x : ℝ) :
    AnalyticAt ℝ (nonlinearity f) x :=
  (p.hol x).deriv.deriv.div (p.hol x).deriv (p.pos x).ne'

theorem PositiveAnalytic.diff (p : PositiveAnalytic f) (x : ℝ) :
    DifferentiableAt ℝ f x := (p.hol x).differentiableAt

theorem PositiveAnalytic.second (p : PositiveAnalytic f) (x : ℝ) :
    deriv (deriv f) x = nonlinearity f x * deriv f x :=
  (div_mul_cancel₀ _ (p.pos x).ne').symm

theorem SmoothPair.positiveAnalytic (s : SmoothPair V) :
    PositiveAnalytic (V:CircleDeg1Lift) :=
  ⟨fun x => s.1 x (mem_univ x),s.pos⟩

theorem SmoothPair.iterate (s : SmoothPair V) (n : ℕ) :
    PositiveAnalytic (V:CircleDeg1Lift)^[n] := by
  refine ⟨fun x => ?_,s.velocity_pos n⟩
  rw [← coe_pow,← Units.val_pow_eq_pow_val]
  exact s.nat n x (mem_univ x)
end Herman
end
end ANNS.ChapterIII.Dynamics
