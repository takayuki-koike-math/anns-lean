module

public import Oka.TopTraceSheaf

/-! Commutation of higher direct image with restriction to a closed analytic subspace and with all infinitesimal neighbourhoods under the top-degree bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))

variable (hE : AnalyticSubset B E)
variable (he : ∀ y ∈ E, Adic.AtMost u q y (moduleSupport M))

include a b hf hM hE he

theorem closed_change :
    Presents c (Components.along D E) (higher u q (toClosed u d E M)) :=
  canonical u q c d a b hf hM (IdealFamily.analytic D b hE)
    (fun y hy => he y ((zeros_along D hE.closed).le hy))

def subspaceIso :
    push (Restriction.map D E) (Restriction.sheaf D c (Parameter.image u M q) E) ≅
      Parameter.image u (closedCoefficients u d E M) q :=
  identify D c (IdealFamily.analytic D b hE) (grauert_on_support u a b hf hM q).1
    (unit_presents D c _ hE.closed)
    (closed_change u q c d a b hf hM hE he)

@[reassoc]
theorem subspaceIso_comm :
    Restriction.unit D c (Parameter.image u M q) E ≫
      (subspaceIso u q c d a b hf hM hE he).hom = higher u q (toClosed u d E M) :=
  identify_comm D c _ _ _ _

theorem thickening (n : ℕ) :
    Presents c (IdealFamily.power D (Components.along D E) n)
      (higher u q (TraceTower.π u d (Components.along D E) M n)) :=
  all_powers u q c d a b hf hM (IdealFamily.analytic D b hE)
    (fun y hy => he y ((zeros_along D hE.closed).le hy)) n
end Oka.Grauert.TopTrace
