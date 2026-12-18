module

public import Oka.NormalizeAxesDensity
public import Oka.NormalizeEmbeddedInverse

/-! Explicit local inverses to the finite projection away from the origin. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

namespace TwoAxes

theorem left_inverse (x : Crossing.axes E F) (h : x.val.1 ≠ 0) :
    HasInverseAt (morphism E F) x := by
  refine inverse_of_ambient (morphism E F) (fun z _ => Crossing.analytic E F z)
    (fun z _ => separated_analytic E F z) x (fun y => left E F y.val.1) ?_ ?_
    (l := fun z => ((z.1,0),0))
    ((analyticAt_fst.prod analyticAt_const).prod analyticAt_const) (Eventually.of_forall fun _ => rfl)
  · exact Subtype.ext (Prod.ext rfl (Or.resolve_right x.property h).symm)
  have c : ContinuousAt (fun z : Crossing.axes E F => z.val.1) x :=
    (continuous_fst.comp continuous_subtypeVal).continuousAt
  exact (c.eventually_ne h).mono fun y hy => only_left E F y hy

theorem right_inverse (x : Crossing.axes E F) (h : x.val.2 ≠ 0) :
    HasInverseAt (morphism E F) x := by
  refine inverse_of_ambient (morphism E F) (fun z _ => Crossing.analytic E F z)
    (fun z _ => separated_analytic E F z) x (fun y => right E F y.val.2) ?_ ?_
    (l := fun z => ((0,z.2),1))
    ((analyticAt_const.prod analyticAt_snd).prod analyticAt_const) (Eventually.of_forall fun _ => rfl)
  · exact Subtype.ext (Prod.ext (Or.resolve_left x.property h).symm rfl)
  have c : ContinuousAt (fun z : Crossing.axes E F => z.val.2) x :=
    (continuous_snd.comp continuous_subtypeVal).continuousAt
  exact (c.eventually_ne h).mono fun y hy => only_right E F y hy

theorem inverse (x : Crossing.axes E F) (h : x ≠ origin E F) :
    HasInverseAt (morphism E F) x := by
  by_cases k : x.val.1 = 0
  · exact right_inverse E F x fun i => h (Subtype.ext (Prod.ext k i))
  exact left_inverse E F x k

theorem reg_of_ne (x : Crossing.axes E F) (h : x ≠ origin E F) : x ∈ reg (target E F) := by
  apply (subspace_reg (fun z _ => Crossing.analytic E F z) x).mpr
  rcases x.property with k|k
  · rw [show x.val = (x.val.1,0) from Prod.ext rfl k]
    exact Crossing.left_smooth _ _ _ fun i => h (Subtype.ext (Prod.ext i k))
  rw [show x.val = (0,x.val.2) from Prod.ext k rfl]
  exact Crossing.right_smooth _ _ _ fun i => h (Subtype.ext (Prod.ext k i))

end TwoAxes
end Oka.Grauert.Normalize
