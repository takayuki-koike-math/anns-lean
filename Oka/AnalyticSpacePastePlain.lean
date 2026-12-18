module

public import Oka.AnalyticSpacePasteGodement

/-! Horizontal pasting for the underived exchange and its degree-zero derived version. -/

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

theorem horizontal_plain :
    plain (commutes (t.paste_horiz s).w) (overComp j a v w) =
      overComp k i (plain (commutes s.w) v) (plain (commutes t.w) w) := by
  ext U x
  let y := action v (pre f.base U.unop) x
  let e := inc (commutes s.w) U.unop
  let l := inc (commutes t.w) (pre k.base U.unop)
  refine (rst_rst L l (pre_le a.base e) (action w _ y)).symm.trans ?_
  exact congrArg (rst L l) (action_res w e y).symm

theorem horizontal_zero :
    BaseSquare.zero (commutes (t.paste_horiz s).w) (overComp j a v w) =
      overComp k i (BaseSquare.zero (commutes s.w) v) (BaseSquare.zero (commutes t.w) w) := by
  unfold BaseSquare.zero
  rw [horizontal_plain s t]
  unfold overComp
  rw [Category.assoc,Category.assoc,Category.assoc,← Functor.map_comp,Iso.inv_hom_id_assoc,
    Functor.map_comp]
  rfl
end BaseChange
end Oka.Grauert.AnalyticSpace
