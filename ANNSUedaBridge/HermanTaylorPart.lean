module

public import ANNSUedaBridge.HermanTaylorAxis

/-! # ANNS III.3.11. The quadratic term after dividing by the real slope. -/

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
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
def taylorPart (V : CircleDeg1Liftˣ) (x : ℝ) (h : ℂ) :=
  h + (nonlinearity (V:CircleDeg1Lift) x:ℂ) * h^2 / 2

def perSlope (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (x : ℝ) (h : ℂ) :=
  (F (x+h) - F x) / ((deriv (V:CircleDeg1Lift) x:ℝ):ℂ)

theorem BandLift.normal_form (a : BandLift V F r) (p : SmoothPair V) (x : ℝ) (h : ℂ) :
    ((deriv (V:CircleDeg1Lift) x:ℝ):ℂ) * (perSlope V F x h - taylorPart V x h) =
      F (x+h) - F x - deriv F x*h - deriv (deriv F) x/2*h^2 := by
  rw [perSlope,taylorPart,mul_sub,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (p.pos x).ne'),
    a.first p,a.second p,p.positiveAnalytic.second x,ofReal_mul]
  ring

structure TaylorControl (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r K : ℝ) : Prop where
  lift : BandLift V F r
  smooth : SmoothPair V
  pos : 0 < K
  second : ∀ x, |nonlinearity (V:CircleDeg1Lift) x| ≤ K
  error : ∀ (x : ℝ) (h : ℂ), ‖h‖ < r →
    ‖perSlope V F x h - taylorPart V x h‖ ≤ K * ‖h‖^3
end Herman
end
end ANNS.ChapterIII.Dynamics
