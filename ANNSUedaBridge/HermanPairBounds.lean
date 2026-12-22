module

public import ANNSUedaBridge.HermanPairSecond

/-! # ANNS III.3.11. Two almost translations on the same disk. -/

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
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
/-- P and Q are the positive and negative returns in this order.
Both are measured in the length P(0). -/
structure ReturnPair (P Q : CircleDeg1Liftˣ) (F G : ℂ → ℂ) (R b d : ℝ) : Prop where
  smooth : SmoothPair P
  sign : 0 < (P:CircleDeg1Lift).translationNumber
  unit : 0 < firstLength P
  axis : ∀ y : ℝ, F y = ((P:CircleDeg1Lift) y:ℂ)
  other : ∀ y : ℝ, G y = ((Q:CircleDeg1Lift) y:ℂ)
  shift : b ∈ Ioo (0:ℝ) 2
  first : DiskJet R d (discrepancy P F)
  hol : AnalyticOnNhd ℂ (scaled P G) (closedBall 0 R)
  bound : ∀ w ∈ closedBall 0 R, ‖scaled P G w - (w-b)‖ ≤ d

theorem ReturnRoom.pair (a : ReturnRoom V H F θ n x E u r K R d)
    (j : d ≤ ε) (l : 2*d + 16*u*R ≤ ε) :
    ReturnPair (localReturn V θ n x) (localReturn V θ (n+1) x)
      (complexReturn F θ n x) (complexReturn F θ (n+1) x) R (backwardLength V θ n x) ε := by
  have q := a.returns
  have p := a.first_disk
  exact ⟨(q.arc.smooth.lap _ _).rebase _,
    by rw [q.arc.period_length]; exact q.positive,by rw [return_length]; exact q.orbit.pos,
    a.taylor.lift.return_axis _ _ _,a.taylor.lift.return_axis _ _ _,q.backward a.size,
    ⟨p.nonneg.trans j,p.reg,fun w h => (p.bound w h).trans j⟩,a.second_disk.1,
    fun w h => (a.second_disk.2 w h).trans l⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
