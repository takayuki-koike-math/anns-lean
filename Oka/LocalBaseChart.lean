module

public import Oka.LocalBaseJets

/-! Transport of both surjectivity and bijectivity under excision at every order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)

theorem chart_surjective (n : ℕ) :
    Function.Surjective (LocalAdic.change u M q c p P a hp n) ↔
      Function.Surjective (chartComparison u M q c p P n) := by
  have h : ⇑(LocalAdic.change u M q c p P a hp n) =
      excision u M q c p P a hp n ∘
        (chartComparison u M q c p P n ∘ jetChart u M q c p P n) :=
    funext (change_chart u M q c p P a hp n)
  rw [h,Function.Surjective.of_comp_iff' (excision u M q c p P a hp n).bijective]
  exact Function.Surjective.of_comp_iff _ (jetChart u M q c p P n).surjective

theorem chart_bijective (n : ℕ) :
    Function.Bijective (LocalAdic.change u M q c p P a hp n) ↔
      Function.Bijective (chartComparison u M q c p P n) := by
  have h : ⇑(LocalAdic.change u M q c p P a hp n) =
      excision u M q c p P a hp n ∘
        (chartComparison u M q c p P n ∘ jetChart u M q c p P n) :=
    funext (change_chart u M q c p P a hp n)
  rw [h,Function.Bijective.of_comp_iff' (excision u M q c p P a hp n).bijective]
  exact Function.Bijective.of_comp_iff _ (jetChart u M q c p P n).bijective

abbrev compareAt := Adic.compare (openLift u P.U) (localSource (f := f) M P.U)
  q (subScalars P.U c) P.x P.list

theorem surjective :
    Function.Surjective (LocalAdic.change u M q c p P a hp 1) ↔
      Function.Surjective (compareAt u M q c p P) := by
  rw [chart_surjective,chartComparison,mixed_one]

theorem bijective :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) ↔
      Function.Bijective (compareAt u M q c p P) := by
  rw [chart_bijective,chartComparison,mixed_one]
end Oka.Grauert.LocalBase
