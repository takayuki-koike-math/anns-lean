module

public import Oka.AnalyticSpacePastePlain

/-! Horizontal pasting for the morphisms between actual right derived functors, proved by simultaneous Godement shifting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable (s : IsPullback j g f k) (t : IsPullback a b g i)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R} {L : SheafOfModules.{0} T.R}
variable (v : M ⟶ push j.lift.σ N) (w : N ⟶ push a.lift.σ L)

theorem horizontal_derived (q : ℕ) :
    derived (commutes (t.paste_horiz s).w) (overComp j a v w) X.scalars T.scalars q =
    overComp k i (derived (commutes s.w) v X.scalars W.scalars q)
      (derived (commutes t.w) w W.scalars T.scalars q) := by
  induction q generalizing M N L with
  | zero => exact horizontal_zero s t v w
  | succ q ih =>
    rw [← cancel_epi (BaseSquare.shift f.lift.σ X.scalars M q),derived_step,quotient_comp,ih]
    unfold overComp
    rw [derived_step_assoc,Category.assoc,
      ← Functor.map_comp (direct k.lift.σ) (BaseSquare.shift g.lift.σ W.scalars N q),
      derived_step,Functor.map_comp]
    rfl
end BaseChange
end Oka.Grauert.AnalyticSpace
