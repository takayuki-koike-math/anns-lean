module

public import Oka.ClosedQuotientThickening
public import Oka.RegularHom
public import Oka.RestrictionComparison

/-! The canonical closed immersion, including surjectivity and defining ideal of its actual pullback on local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (b : Atlas B) (h : IdealFamily.Local F)

open RegularSequence

theorem pull_eq (p : zeros F) :
    pullAt (inclusionLift D F b h) p = stalkMap D F p := rfl

theorem pull_surjective (p : zeros F) :
    Function.Surjective (pullAt (inclusionLift D F b h) p) :=
  stalkMap_surjective D F p

theorem pull_kernel (p : zeros F) :
    RingHom.ker (pullAt (inclusionLift D F b h) p) = F p.val :=
  stalkMap_kernel D F (membership F h) p

theorem pull_quotient (p : zeros F) (s : stalk S p.val) :
    stalkEquiv D F (membership F h) p (pullAt (inclusionLift D F b h) p s) =
      mk D F p.val s := stalkEquiv_map D F (membership F h) p s

include D b h
theorem closed_embedding : Topology.IsClosedEmbedding (Restriction.inclusion (zeros F)) :=
  (h.analytic D b).closed.isClosedEmbedding_subtypeVal

theorem proper : IsProperMap (Restriction.inclusion (zeros F)) :=
  (closed_embedding D F b h).isProperMap

theorem finite_over : FiniteOver (Restriction.inclusion (zeros F)) :=
  Restriction.finite (h.analytic D b).closed

theorem locally_compact [LocallyCompactSpace Y] : LocallyCompactSpace (zeros F) :=
  (h.analytic D b).closed.isLocallyClosed.locallyCompactSpace
end Oka.Grauert.ClosedQuotient
