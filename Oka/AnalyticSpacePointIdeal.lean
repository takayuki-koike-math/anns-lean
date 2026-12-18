module

public import Oka.AnalyticSpacePoint
public import Oka.AnalyticSpaceImmersionKernel
public import Oka.IdealBaseGlobal
public import Oka.IdealTowerSingleton

/-! Closed fibres of morphisms to arbitrary analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem pointIdeal_locus (x : X) : (pointIdeal x).locus = {x} := by
  rw [pointIdeal,ClosedImmersion.defining_locus]
  ext y
  exact ⟨fun ⟨_,h⟩ => Eq.symm h,fun h => ⟨star,Eq.symm h⟩⟩

theorem pointIdeal_away {x y : X} (h : y ≠ x) : (pointIdeal x).ideal y = ⊤ := by
  by_contra t
  exact h ((pointIdeal_locus x).le (show y ∈ (pointIdeal x).locus from t))

theorem pointIdeal_eq (x : X) :
    (pointIdeal x).ideal = TraceFormal.pointIdeal X.T x := by
  funext y
  by_cases h : y = x
  · subst y
    rw [pointIdeal_here,TraceFormal.pointIdeal,IdealFamily.along_point]
  rw [pointIdeal_away h]
  symm
  by_contra t
  exact h ((IdealFamily.zeros_along X.T (isClosed_singleton (x := x))).le
    (show y ∈ IdealFamily.zeros (Components.along X.T {x}) from t))

abbrev closedFibre (f : X ⟶ Y) (y : Y) := (pointIdeal y).inverse f

theorem fibre_locus (f : X ⟶ Y) (y : Y) :
    (closedFibre f y).locus = {x | f.base x = y} := by
  rw [closedFibre,ClosedIdeal.inverse_locus,pointIdeal_locus]
  rfl

def onFibre (f : X ⟶ Y) (y : Y) (x : X) (e : f.base x = y) :
    (closedFibre f y).space :=
  (⟨x,(fibre_locus f y).ge e⟩ : (closedFibre f y).locus)

theorem fibre_isPullback (f : X ⟶ Y) (y : Y) :
    IsPullback (closedFibre f y).inclusion ((pt_closed (pointIn y)).map f) f (pointIn y) :=
  (pt_closed (pointIn y)).isPullback f

theorem fibre_kernel (f : X ⟶ Y) (y : Y) (x : X) (e : f.base x = y) :
    RingHom.ker ((closedFibre f y).inclusion.stalkMap (onFibre f y x e)) =
      (maximal Y.T y).map (f.atPoint x e) := by
  subst y
  rw [ClosedIdeal.kernel]
  change ((pointIdeal _).ideal (f.base x)).map (f.stalkMap x) = _
  rw [pointIdeal_here]
  rfl
end Oka.Grauert.AnalyticSpace
