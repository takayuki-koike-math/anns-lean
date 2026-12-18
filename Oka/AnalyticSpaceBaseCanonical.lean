module

public import Oka.AnalyticSpaceFiniteLimits
public import Oka.AnalyticSpaceBaseNatural
public import Oka.AnalyticSpaceBaseCriteria

/-! Grauert and base change for the categorical pullback, with only the two original morphisms as input. -/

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
variable (f : X ⟶ Y) (k : Z ⟶ Y)
variable {M N : SheafOfModules.{0} X.R}

abbrev comparison (q : ℕ) (M : SheafOfModules.{0} X.R) :
    (pull k).obj ((image f q).obj M) ⟶
      (image (pullback.snd f k) q).obj ((pull (pullback.fst f k)).obj M) :=
  change (FibreProduct.canonical f k) q M

theorem comparison_natural (q : ℕ) (a : M ⟶ N) :
    (pull k).map ((image f q).map a) ≫ comparison f k q N =
      comparison f k q M ≫ (image (pullback.snd f k) q).map ((pull (pullback.fst f k)).map a) :=
  natural (FibreProduct.canonical f k) q a

theorem pullback_proper (h : IsProperMap f.base) :
    IsProperMap (pullback.snd f k).base := proper (FibreProduct.canonical f k) h

theorem pullback_coherent (h : ProperSupport f.base M) (m : Coherent X.R M) (q : ℕ) :
    Coherent Z.R ((image (pullback.snd f k) q).obj ((pull (pullback.fst f k)).obj M)) :=
  coherent_image (FibreProduct.canonical f k) h m q

theorem flat_comparison (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ∀ z, FlatAt k z) (q : ℕ) : IsIso (comparison f k q M) :=
  flat_change (FibreProduct.canonical f k) h m l q

def flatIso (h : ProperSupport f.base M) (m : Coherent X.R M) (l : ∀ z, FlatAt k z) (q : ℕ) :
    (pull k).obj ((image f q).obj M) ≅
      (image (pullback.snd f k) q).obj ((pull (pullback.fst f k)).obj M) :=
  iso (FibreProduct.canonical f k) h m l q

theorem flatIso_hom (h : ProperSupport f.base M) (m : Coherent X.R M) (l : ∀ z, FlatAt k z)
    (q : ℕ) : (flatIso f k h m l q).hom = comparison f k q M := rfl

theorem comparison_of_beta (h : ProperSupport f.base M) (m : Coherent X.R M) (q : ℕ)
    (l : ∀ z, FlatAlong f.lift M (k.base z) X.scalars)
    (b : ∀ z, Function.Surjective (FlatFamily.beta f.lift M Y.scalars X.atlas Y.atlas q
      (k.base z))) : IsIso (comparison f k q M) :=
  of_beta (FibreProduct.canonical f k) h m q l b
end BaseChange
end Oka.Grauert.AnalyticSpace
