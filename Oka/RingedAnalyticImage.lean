module

public import Oka.RingedAnalyticSets
public import Oka.RingedAnalyticMap
public import Oka.GrauertLocalRelativeRemmert
public import Oka.FibreAnalytic

/-! Remmert's theorem with local equations expressed in the original (possibly nonreduced) ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.LocallyAnalytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}
variable (a : LocallyAnalytic R d) (b : LocallyAnalytic S c) (m : ComplexMap σ d c)

variable {E : Set X} {F : Set Y}
include a b m

theorem preimage (h : b.Equations F) : a.Equations (f ⁻¹' F) :=
  a.analytic_iff.mpr (analytic_preimage (a.hol b m) (b.analytic_iff.mp h))

theorem image (h : a.Equations E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ f ⁻¹' ({y} : Set Y)).Pairwise
      (fun x z => Disjoint (𝓝 x) (𝓝 z))) : b.Equations (f '' E) :=
  b.analytic_iff.mpr (remmert_separated (a.hol b m) a.atlas b.atlas (a.analytic_iff.mp h) p s)

theorem image_ideal (h : a.Equations E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ f ⁻¹' ({y} : Set Y)).Pairwise
      (fun x z => Disjoint (𝓝 x) (𝓝 z))) : Coherent S (b.ideal (f '' E)) :=
  (b.equations_iff_coherent.mp (a.image b m h p s)).2

theorem remmert (p : IsProperMap f) (s : IsSeparatedMap f) :
    b.Equations (Set.range f) :=
  b.analytic_iff.mpr (remmert_separated_range (a.hol b m) a.atlas b.atlas p s)

theorem remmert_hausdorff [T2Space X] [T2Space Y] (p : IsProperMap f) :
    b.Equations (Set.range f) :=
  b.analytic_iff.mpr (Grauert.remmert_hausdorff_range (a.hol b m) a.atlas b.atlas p)
end Oka.Grauert.Ringed.LocallyAnalytic
