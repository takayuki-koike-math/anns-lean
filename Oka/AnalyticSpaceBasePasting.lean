module

public import Oka.AnalyticSpaceBasePlain

/-! Pasting law for the ordinary base-change comparison in a pair of vertical pullback squares. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z P P' : AnalyticSpace}
variable {j : W ⟶ X} {a : W ⟶ P'} {q : X ⟶ P} {r : P' ⟶ P}
variable {b : P' ⟶ Z} {d : P ⟶ Y} {k : Z ⟶ Y}
variable (s : IsPullback j a q r) (t : IsPullback r b d k)
variable (M : SheafOfModules.{0} X.R)

theorem plain_paste :
    plain (commutes (s.paste_vert t).w) (Ringed.unit j.lift.σ M) =
      plain (commutes t.w) (plain (commutes s.w) (Ringed.unit j.lift.σ M)) := by
  ext U x
  exact (rst_rst ((pull j).obj M) (inc (commutes t.w) U.unop |> pre_le a.base)
    (inc (commutes s.w) (pre d.base U.unop))
    (action (Ringed.unit j.lift.σ M) (pre (q ≫ d).base U.unop) x)).symm

theorem ordinary_paste :
    ordinary (s.paste_vert t) M =
      ordinary t (push q.lift.σ M) ≫ (direct b.lift.σ).map (ordinary s M) := by
  apply Ringed.unique k.lift.σ
  refine (ordinary_triangle _ _).trans ((plain_paste s t M).trans ?_)
  change _ = Ringed.unit k.lift.σ (push d.lift.σ (push q.lift.σ M)) ≫
    (direct k.lift.σ).map (ordinary t (push q.lift.σ M) ≫ (direct b.lift.σ).map (ordinary s M))
  rw [Functor.map_comp,← Category.assoc,ordinary_triangle]
  unfold plain
  rw [Category.assoc,← forward_natural,← Category.assoc,← Functor.map_comp,ordinary_triangle]
  rfl
end BaseChange
end Oka.Grauert.AnalyticSpace
