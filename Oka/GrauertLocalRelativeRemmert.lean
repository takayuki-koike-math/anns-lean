module

public import Oka.GrauertLocalRelative
public import Oka.GrauertLocalRemmert

/-! Proper images of analytic subsets under separation only on the supported fibres, with locally analytic ambient spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {E : Set X}
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)

include g a b

theorem remmert_separated (h : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ f ⁻¹' ({y} : Set Y)).Pairwise
      (fun x z => Disjoint (𝓝 x) (𝓝 z))) :
    AnalyticSubset B (f '' E) := by
  have k := Remmert.support_proper (f := f) A h.closed p
  have c := k.closed_image
  rw [Remmert.quotient_support,h.closed.closure_eq] at c
  have d : SeparatedOnSupport f (Remmert.QuotientSheaf A E) := by
    unfold SeparatedOnSupport
    rw [Remmert.quotient_support,h.closed.closure_eq]
    exact s
  apply Remmert.analytic_of_finite c
  apply Remmert.ideal_finite_of_push g
  exact coherent_via_iso (zeroth g.ringMap _).symm
    (grauert_separated_on_support (liftReduced g) a b k d (a.quotient_coherent h) 0)

theorem remmert_separated_ideal (h : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ f ⁻¹' ({y} : Set Y)).Pairwise
      (fun x z => Disjoint (𝓝 x) (𝓝 z))) :
    Coherent B.R (B.vanishingIdeal (f '' E)) :=
  b.vanishing_coherent (remmert_separated g a b h p s)

theorem remmert_separated_range (p : IsProperMap f) (s : IsSeparatedMap f) : AnalyticSubset B (Set.range f) := by
  simpa only [Set.image_univ] using remmert_separated g a b (analytic_univ A)
    (p.restrict isClosed_univ) (by
      have e := separated_on_support (M := Remmert.QuotientSheaf A Set.univ) s
      unfold SeparatedOnSupport at e
      rwa [Remmert.quotient_support,closure_univ] at e)
end Oka.Grauert
