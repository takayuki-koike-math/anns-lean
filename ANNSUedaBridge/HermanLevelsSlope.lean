module

public import ANNSUedaBridge.HermanLevelsOrder

/-! # ANNS III.3.11. Logarithmic derivatives along the orbit. -/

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
def velocity (V : CircleDeg1Liftˣ) (n : ℕ) (x : ℝ) := deriv ((V:CircleDeg1Lift)^[n]) x

def logSlope (V : CircleDeg1Liftˣ) (x : ℝ) := Real.log (deriv (V:CircleDeg1Lift) x)

def slopeSum (V : CircleDeg1Liftˣ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, logSlope V ((V:CircleDeg1Lift)^[i] x)

theorem SmoothPair.differentiable (s : SmoothPair V) : Differentiable ℝ (V:CircleDeg1Lift) :=
  fun x => (s.1 x (mem_univ x)).differentiableAt

theorem SmoothPair.velocity_exp (s : SmoothPair V) (n : ℕ) (x : ℝ) :
    velocity V n x = Real.exp (slopeSum V n x) :=
  (Denjoy.iterate_log V s.differentiable s.pos n x).deriv

theorem SmoothPair.velocity_pos (s : SmoothPair V) (n : ℕ) (x : ℝ) : 0 < velocity V n x := by
  rw [s.velocity_exp]
  exact Real.exp_pos _

structure SlopeBound (V : CircleDeg1Liftˣ) (L : ℝ) : Prop where
  val : 0 ≤ L
  lip : ∀ x y : ℝ, |logSlope V x - logSlope V y| ≤ L * |x-y|

theorem SmoothPair.slope_bound (s : SmoothPair V) : ∃ L, SlopeBound V L := by
  have hc : ContDiff ℝ 1 (deriv (V : CircleDeg1Lift)) := ContDiff.deriv' (n := 1) s.contDiff
  obtain ⟨L,p,j⟩ := Denjoy.lipschitz_periodic (Denjoy.periodic_log_deriv V)
    (hc.log (fun x => (s.pos x).ne'))
  exact ⟨L,p,j⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
