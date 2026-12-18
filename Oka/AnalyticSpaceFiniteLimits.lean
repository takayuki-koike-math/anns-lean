module

public import Oka.AnalyticSpaceFibreExistence

/-! All finite limits exist in the category of second countable analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem has_pullbacks : HasPullbacks AnalyticSpace := by
  let _ : ∀ {X Z Y : AnalyticSpace} {f : X ⟶ Y} {k : Z ⟶ Y}, HasLimit (cospan f k) :=
    fun {_ _ _ f k} => FibreProduct.has f k
  exact hasPullbacks_of_hasLimit_cospan AnalyticSpace

theorem finite_limits : HasFiniteLimits AnalyticSpace := by
  let _ := has_terminal
  let _ := has_pullbacks
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

attribute [instance] finite_limits

namespace FibreProduct
variable {f : X ⟶ Y} {k : Z ⟶ Y} {j : W ⟶ X} {g : W ⟶ Z}

def iso (sq : IsPullback j g f k) : W ≅ space f k :=
  IsPullback.isoIsPullback X Z sq (square f k)

theorem iso_left (sq : IsPullback j g f k) : (iso sq).hom ≫ left f k = j :=
  IsPullback.isoIsPullback_hom_fst X Z sq (square f k)

theorem iso_right (sq : IsPullback j g f k) : (iso sq).hom ≫ right f k = g :=
  IsPullback.isoIsPullback_hom_snd X Z sq (square f k)

theorem iso_inclusion (sq : IsPullback j g f k) :
    (iso sq).hom ≫ inclusion f k = ProductPatch.pair j g := by
  apply ProductPatch.jointly_monic
  · rw [Category.assoc,ProductPatch.pair_left]
    exact iso_left sq
  rw [Category.assoc,ProductPatch.pair_right]
  exact iso_right sq

theorem closed (sq : IsPullback j g f k) : ClosedImmersion (ProductPatch.pair j g) :=
  (iso_inclusion sq) ▸ ((ClosedImmersion.of_iso (iso sq)).comp (ideal f k).immersion)

def canonicalIso (f : X ⟶ Y) (k : Z ⟶ Y) : pullback f k ≅ space f k :=
  iso (IsPullback.of_hasPullback f k)

theorem canonical (f : X ⟶ Y) :
    ∀ k : Z ⟶ Y, IsPullback (pullback.fst f k) (pullback.snd f k) f k :=
  fun k => IsPullback.of_hasPullback f k
end FibreProduct
end Oka.Grauert.AnalyticSpace
