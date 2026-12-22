module

public import ANNSUedaBridge.HermanReturnLink

/-! # ANNS III.3.11. Transport rotation numbers and analytic conjugacies through all levels. -/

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

variable {P : ℕ → CircleDeg1Liftˣ} {F : ℕ → ℂ → ℂ} {w : ℕ → ℝ}

structure Chain (θ : ℝ) (P : ℕ → CircleDeg1Liftˣ) : Prop where
  start : (P 0:CircleDeg1Lift).translationNumber = alpha θ 0
  change : ∀ n, ReturnStep (P n) (P (n+1)) (alpha θ n)

theorem Chain.number (s : Chain θ P) (h : Irrational θ) (n : ℕ) :
    (P n:CircleDeg1Lift).translationNumber = alpha θ n := by
  induction n with
  | zero => exact s.start
  | succ n ih => exact (s.change n).rotation h ih

theorem Chain.conjugate (s : Chain θ P) (h : Irrational θ) (n : ℕ) :
    RotationConjugate (P n) (alpha θ n) ↔ RotationConjugate (P 0) (alpha θ 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((s.change n).conjugate h).trans ih

/-- Only analytic extensions and estimates of their widths are needed
in addition to the real coordinates. Rotation and descent are conclusions. -/
structure Estimates (P : ℕ → CircleDeg1Liftˣ) (F : ℕ → ℂ → ℂ) (w : ℕ → ℝ) : Prop where
  divergent : Tendsto w atTop atTop
  hol : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) (band (w n))
  injective : ∀ᶠ n in atTop, InjOn (F n) (band (w n))
  real : ∀ᶠ n in atTop, ∀ x : ℝ, F n x = ((P n:CircleDeg1Lift) x:ℂ)

theorem Chain.wide (s : Chain θ P) (h : Irrational θ) (e : Estimates P F w) :
    ∀ᶠ n in atTop, Wide (P n) (F n) (alpha θ n) (w n) := by
  filter_upwards [e.divergent.eventually (eventually_gt_atTop 0),e.hol,e.injective,e.real]
    with n hn a i r
  exact ⟨hn,a,i,r,s.number h n⟩

theorem Chain.linearizes (s : Chain θ P) (h : IsHerman θ) (e : Estimates P F w)
    (p : 1 ≤ C) (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1))) :
    RotationConjugate (P 0) (alpha θ 0) := by
  obtain ⟨n,a⟩ := (conjugacies_frequently h e.divergent p g (s.wide h.1 e)).exists
  exact (s.conjugate h.1 n).mp a

end Herman
end
end ANNS.ChapterIII.Dynamics
