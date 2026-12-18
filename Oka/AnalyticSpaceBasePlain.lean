module

public import Oka.AnalyticSpaceBaseModules

/-! The degree zero derived comparison is conjugate to the ordinary comparison defined by adjunction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R)

def ordinary :
    (pull k).obj (push f.lift.σ M) ⟶ push g.lift.σ ((pull j).obj M) :=
  Ringed.adjoint k.lift.σ (plain (commutes sq.w) (Ringed.unit j.lift.σ M))

theorem ordinary_triangle :
    Ringed.unit k.lift.σ (push f.lift.σ M) ≫ (direct k.lift.σ).map (ordinary sq M) =
      plain (commutes sq.w) (Ringed.unit j.lift.σ M) :=
  Ringed.triangle _ _

theorem ordinary_square :
    (pull k).map (zeroth f.lift.σ M).hom ≫ ordinary sq M =
      change sq 0 M ≫ (zeroth g.lift.σ ((pull j).obj M)).hom := by
  apply Ringed.adjoint_natural k.lift.σ
    (derived (commutes sq.w) (Ringed.unit j.lift.σ M) X.scalars W.scalars 0)
  rw [BaseSquare.derived_zero,BaseSquare.zero,Category.assoc,Category.assoc,
    ← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]

theorem ordinary_eq :
    ordinary sq M = (pull k).map (zeroth f.lift.σ M).inv ≫ change sq 0 M ≫
      (zeroth g.lift.σ ((pull j).obj M)).hom := by
  rw [← ordinary_square,← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.id_comp]

theorem zero_eq :
    change sq 0 M = (pull k).map (zeroth f.lift.σ M).hom ≫ ordinary sq M ≫
      (zeroth g.lift.σ ((pull j).obj M)).inv := by
  rw [← Category.assoc,ordinary_square,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem ordinary_iso : IsIso (ordinary sq M) ↔ IsIso (change sq 0 M) := by
  constructor
  · intro e
    rw [zero_eq]
    infer_instance
  intro e
  rw [ordinary_eq]
  infer_instance

theorem ordinary_epi : Epi (ordinary sq M) ↔ Epi (change sq 0 M) := by
  constructor
  · intro e
    rw [zero_eq]
    infer_instance
  intro e
  rw [ordinary_eq]
  infer_instance

theorem ordinary_mono : Mono (ordinary sq M) ↔ Mono (change sq 0 M) := by
  constructor
  · intro e
    rw [zero_eq]
    infer_instance
  intro e
  rw [ordinary_eq]
  infer_instance
end BaseChange
end Oka.Grauert.AnalyticSpace
