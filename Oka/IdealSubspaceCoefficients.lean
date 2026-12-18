module

public import Oka.IdealSubspaceUnit

/-! The inverse-image quotient coefficients and their precise topological support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Components
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

abbrev closedCoefficients (d : ℂ →+* Coeff R ⊤) (E : Set Y) (M : SheafOfModules.{0} R) :=
  quotient d (pulled u (Components.along D E)) M

abbrev toClosed (d : ℂ →+* Coeff R ⊤) (E : Set Y) (M : SheafOfModules.{0} R) :
    M ⟶ closedCoefficients u d E M :=
  proj d (pulled u (Components.along D E)) M

theorem closed_support (a : Atlas A) (b : Atlas B) (hE : AnalyticSubset B E)
    (hM : Coherent R M) :
    moduleSupport (closedCoefficients u d E M) = moduleSupport M ∩ f ⁻¹' E := by
  have h := (IdealFamily.analytic D b hE).pulled u
  rw [closedCoefficients,h.support_eq T d a hM,zeros_pulled u _ a b,zeros_along D hE.closed]

theorem closed_coherent (b : Atlas B) (hE : AnalyticSubset B E)
    (hM : Coherent R M) : Coherent R (closedCoefficients u d E M) :=
  ((IdealFamily.analytic D b hE).pulled u).coherent T d hM

theorem closed_presentation (b : Atlas B) (hE : AnalyticSubset B E)
    (hM : M.IsFiniteType) :
    Presents d (pulled u (Components.along D E)) (toClosed u d E M) :=
  ((IdealFamily.analytic D b hE).pulled u).presents T d hM
end Oka.Grauert.IdealFamily
