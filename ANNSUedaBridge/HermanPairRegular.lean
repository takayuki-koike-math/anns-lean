module

public import ANNSUedaBridge.HermanPairRecover

/-! # ANNS III.3.11. Analyticity of the recovered factor and its inverse. -/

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
theorem factor_smooth (a : Normalizes P A) (l : 0 < u) (k : ℝ)
    (e : ∀ t, exchangeFactor H A x u ((Q:CircleDeg1Lift) t) = k+t) (q : SmoothPair Q) :
    SmoothPair H := by
  constructor
  · rw [show ⇑(H:CircleDeg1Lift) = _ from funext (recover_factor l k e)]
    intro y _
    exact (analyticAt_const.add ((q.2 _ (mem_univ _)).comp (f:=fun z => -A (z-x))
      ((a.hol _).comp (f:=fun z => z-x) (analyticAt_id.sub analyticAt_const)).neg)).neg.mul
        analyticAt_const
  · rw [show ⇑(↑H⁻¹:CircleDeg1Lift) = _ from funext (recover_inverse l k e)]
    intro y _
    exact analyticAt_const.add ((a.inv _).comp (f:=fun z => -(Q:CircleDeg1Lift) (-z/u-k))
      ((q.1 _ (mem_univ _)).comp (f:=fun z => -z/u-k)
        ((analyticAt_id.neg.div analyticAt_const l.ne').sub analyticAt_const)).neg)
end Herman
end
end ANNS.ChapterIII.Dynamics
