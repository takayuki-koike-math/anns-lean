module

public import Oka.AnalyticSpaceBaseFiniteOrdinary
public import Oka.DerivedPush

/-! Finite proper direct images commute with every analytic base change. The positive degree assertion needs no coherence hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R)
variable (h : IsProperMap f.base) (e : FiniteOver f.base)
include h e

theorem finite_positive (q : ℕ) : IsIso (change sq (q+1) M) := by
  have a : IsZero ((image f (q+1)).obj M) := Transfer.higher_zero f.lift.σ e q M
  have b : IsZero ((pull k).obj ((image f (q+1)).obj M)) :=
    (IsZero.iff_id_eq_zero _).mpr (by
      rw [← CategoryTheory.Functor.map_id,(IsZero.iff_id_eq_zero _).mp a,CategoryTheory.Functor.map_zero])
  have c : IsZero ((image g (q+1)).obj ((pull j).obj M)) :=
    Transfer.higher_zero g.lift.σ (finite_over sq h e) q _
  exact ⟨⟨0,b.eq_of_src _ _,c.eq_of_src _ _⟩⟩

theorem finite_change (m : Coherent X.R M) (q : ℕ) : IsIso (change sq q M) := by
  cases q with
  | zero => exact finite_zero sq M h e m
  | succ n => exact finite_positive sq M h e n

omit h e in
theorem finite_comparison (f : X ⟶ Y) (k : Z ⟶ Y)
    (h : IsProperMap f.base) (e : FiniteOver f.base)
    (m : Coherent X.R M) (q : ℕ) : IsIso (comparison f k q M) :=
  finite_change (FibreProduct.canonical f k) M h e m q
end BaseChange
end Oka.Grauert.AnalyticSpace
