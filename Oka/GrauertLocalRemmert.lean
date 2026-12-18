module

public import Oka.GrauertLocalHausdorff
public import Oka.GrauertLocalCoherence
public import Oka.RemmertSupport

/-! Remmert's mapping theorem and the coherent ideal of the image for arbitrary Hausdorff analytic spaces, assuming properness only on the analytic subset. -/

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
variable [T2Space X] [T2Space Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)

include g a b

theorem remmert_hausdorff (h : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val)) :
    AnalyticSubset B (f '' E) := by
  have k := Remmert.support_proper (f := f) A h.closed p
  have c := k.closed_image
  rw [Remmert.quotient_support,h.closed.closure_eq] at c
  apply Remmert.analytic_of_finite c
  apply Remmert.ideal_finite_of_push g
  exact coherent_via_iso (zeroth g.ringMap _).symm
    (grauert_hausdorff_on_support (liftReduced g) a b k (a.quotient_coherent h) 0)

theorem remmert_ideal (h : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val)) :
    Coherent B.R (B.vanishingIdeal (f '' E)) :=
  b.vanishing_coherent (remmert_hausdorff g a b h p)

theorem remmert_hausdorff_range (p : IsProperMap f) : AnalyticSubset B (Set.range f) := by
  simpa only [Set.image_univ] using remmert_hausdorff g a b (analytic_univ A)
    (p.restrict isClosed_univ)
end Oka.Grauert
