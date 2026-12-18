module

public import Oka.AnalyticSpaceSteinComparison
public import Oka.AnalyticSpaceBaseFiniteCancel
public import Oka.AnalyticSpaceSteinUnitTests

/-! Cancel the finite map from the degree-zero comparison, for any coherent coefficients on the original analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {P P' : AnalyticSpace} {q : X ⟶ P} {d : P ⟶ Y}
variable {r : P' ⟶ P} {b : P' ⟶ Z}
variable (h : IsSteinFactorization f q d) (t : IsPullback r b d k)
include h t

open BaseChange

theorem cancel_mono {a : W ⟶ P'} (s : IsPullback j a q r) (l : a ≫ b = g)
    (M : SheafOfModules.{0} X.R) (m : Coherent X.R M) :
    Mono (change sq 0 M) ↔ Mono (change s 0 M) := by
  have e := h.factor
  subst f
  subst g
  exact pasted_mono s t M h.proper h.finite
    (coherent_via_iso (zeroth q.lift.σ M).symm (grauert q h.projection.proper m 0))

theorem cancel_epi {a : W ⟶ P'} (s : IsPullback j a q r) (l : a ≫ b = g)
    (M : SheafOfModules.{0} X.R) (m : Coherent X.R M) :
    Epi (change sq 0 M) ↔ Epi (change s 0 M) := by
  have e := h.factor
  subst f
  subst g
  exact pasted_epi s t M h.proper h.finite
    (coherent_via_iso (zeroth q.lift.σ M).symm (grauert q h.projection.proper m 0))

theorem cancel_iso {a : W ⟶ P'} (s : IsPullback j a q r) (l : a ≫ b = g)
    (M : SheafOfModules.{0} X.R) (m : Coherent X.R M) :
    IsIso (change sq 0 M) ↔ IsIso (change s 0 M) := by
  have e := h.factor
  subst f
  subst g
  exact pasted_iso s t M h.proper h.finite
    (coherent_via_iso (zeroth q.lift.σ M).symm (grauert q h.projection.proper m 0))

theorem first_mono :
    Mono (change sq 0 (SheafOfModules.unit X.R)) ↔
      Mono (Evaluated.unitMap (first sq h t).lift.σ) :=
  (cancel_mono sq h t (square sq h t) (factor sq h t) _ X.coherent).trans
    (SteinProjection.change_mono _ h.projection)

theorem first_epi :
    Epi (change sq 0 (SheafOfModules.unit X.R)) ↔
      Epi (Evaluated.unitMap (first sq h t).lift.σ) :=
  (cancel_epi sq h t (square sq h t) (factor sq h t) _ X.coherent).trans
    (SteinProjection.change_epi _ h.projection)

theorem first_iso :
    IsIso (change sq 0 (SheafOfModules.unit X.R)) ↔
      IsIso (Evaluated.unitMap (first sq h t).lift.σ) :=
  (cancel_iso sq h t (square sq h t) (factor sq h t) _ X.coherent).trans
    (SteinProjection.change_iso _ h.projection)
end SteinChange
end Oka.Grauert.AnalyticSpace
