module

public import Oka.AnalyticSpaceAdicPoint
public import Oka.AnalyticSpaceAdicFormula

/-! Actual pullback to the infinitesimal neighbourhoods detects every jet of every higher direct image, uniformly in degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {X Y : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (y : Y)
variable (n q : ℕ)

def specializeThick (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :=
  (morph (thickPoint y n).space.scalars (centre y n)
    (change ((thickPoint y n).isPullback f) q M)).comp
      (truncate y n ((image f q).obj M))

include h in
theorem specializeThick_zero (x : G Y.scalars ((image f q).obj M) y) :
    specializeThick y n q f M x = 0 ↔ morph Y.scalars y
        ((image f q).map (TraceTower.π f.lift X.scalars (pointIdeal y).ideal M (n+1))) x = 0 := by
  exact (cut_apply f (thickPoint y n) M q (centre y n) h x).symm ▸
    (map_eq_zero_iff (cutEquiv f (thickPoint y n) M q (centre y n) h)
      (cutEquiv f (thickPoint y n) M q (centre y n) h).injective)

include h m in
theorem thick_order :
    ∃ j ≥ n, ∀ r ≥ j, ∀ q, ∀ x : G Y.scalars ((image f q).obj M) y,
      specializeThick y r q f M x = 0 →
        FormalLifts.InPower Y.scalars y (maximal Y.T y) ((image f q).obj M) n x := by
  obtain ⟨j,a,t⟩ := kernel_order h m y (pointIdeal y).ideal (pointIdeal y).finite n
  refine ⟨j,a,fun r e i x s => ?_⟩
  have b := t (r+1) (e.trans (Nat.le_succ r)) i x ((specializeThick_zero h y r i x).mp s)
  rwa [pointIdeal_here] at b
end BaseChange
end Oka.Grauert.AnalyticSpace
