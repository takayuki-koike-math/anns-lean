module

public import Oka.AnalyticSpaceSteinComparison
public import Oka.AnalyticSpaceSteinFactorization
public import Oka.AnalyticSpaceBaseCanonical

/-! Comparison of the canonical Stein spaces of a map and its categorical pullback. Flatness gives a canonical isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinModel
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (k : Z ⟶ Y) (h : IsProperMap f.base)

abbrev changed (f : X ⟶ Y) (k : Z ⟶ Y) := pullback.snd f k

theorem changed_proper (f : X ⟶ Y) (k : Z ⟶ Y) (h : IsProperMap f.base) : IsProperMap (changed f k).base :=
  BaseChange.pullback_proper f k h

abbrev changeFirst : pullback f k ⟶ pullback (last f h) k :=
  SteinChange.first (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k)

abbrev comparison :
    space (changed f k) (changed_proper f k h) ⟶ pullback (last f h) k :=
  SteinChange.comparison (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h))

theorem comparison_first :
    first (changed f k) (changed_proper f k h) ≫ comparison f k h = changeFirst f k h :=
  SteinChange.triangle _ _ _ _

theorem comparison_last :
    comparison f k h ≫ pullback.snd (last f h) k =
      last (changed f k) (changed_proper f k h) :=
  SteinChange.over _ _ _ _

theorem comparison_finite : FiniteOver (comparison f k h).base :=
  SteinChange.comparison_finite _ _ _ _

theorem comparison_bijective : Function.Bijective (comparison f k h).base :=
  SteinChange.bijective _ _ _ _

def comparisonHomeomorph :
    space (changed f k) (changed_proper f k h) ≃ₜ (pullback (last f h) k).carrier :=
  SteinChange.homeomorph (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h))

theorem comparison_iff :
    IsIso (comparison f k h) ↔ IsIso (changeFirst f k h).lift.σ :=
  (SteinChange.iso_iff (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h))).trans
    ⟨fun u => u.structure_iso,fun u => ⟨SteinChange.proper _ _ _,u⟩⟩

theorem comparison_iso (l : ∀ z, BaseChange.FlatAt k z) : IsIso (comparison f k h) :=
  SteinChange.flat_iso (FibreProduct.canonical f k) (factorization f h)
    (FibreProduct.canonical (last f h) k) (factorization (changed f k) (changed_proper f k h)) l

def comparisonIso (l : ∀ z, BaseChange.FlatAt k z) :
    space (changed f k) (changed_proper f k h) ≅ pullback (last f h) k :=
  let _ := comparison_iso f k h l
  asIso (comparison f k h)
end SteinModel
end Oka.Grauert.AnalyticSpace
