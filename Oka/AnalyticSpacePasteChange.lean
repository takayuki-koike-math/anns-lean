module

public import Oka.AnalyticSpacePasteDerived
public import Oka.AnalyticSpaceAdicDetection

/-! Pasting of analytic base-change morphisms in every degree, including both canonical pullback associativity isomorphisms. -/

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

theorem horizontal_sheaf (q : ℕ) :
    sheafChange (commutes (t.paste_horiz s).w) (overComp j a v w) X.scalars T.scalars q =
      (pullCompose k i ((image f q).obj M)).hom ≫
        (pull i).map (sheafChange (commutes s.w) v X.scalars W.scalars q) ≫
          sheafChange (commutes t.w) w W.scalars T.scalars q := by
  unfold sheafChange
  rw [horizontal_derived s t,adjoint_comp]

theorem adjoint_units (M : SheafOfModules.{0} X.R) (j : W ⟶ X) (a : T ⟶ W) :
    Ringed.adjoint (a ≫ j).lift.σ (overComp j a (Ringed.unit j.lift.σ M)
      (Ringed.unit a.lift.σ ((pull j).obj M))) = (pullCompose j a M).hom := by
  apply Ringed.unique (a ≫ j).lift.σ
  rw [Ringed.triangle,pullCompose_unit]

theorem horizontal_change (q : ℕ) (M : SheafOfModules.{0} X.R) :
    change (t.paste_horiz s) q M ≫ (image b q).map (pullCompose j a M).hom =
      (pullCompose k i ((image f q).obj M)).hom ≫ changeOf (change s q M) t := by
  have h := horizontal_sheaf s t (Ringed.unit j.lift.σ M)
    (Ringed.unit a.lift.σ ((pull j).obj M)) q
  rw [via_pull,adjoint_units] at h
  exact h
end BaseChange
end Oka.Grauert.AnalyticSpace
