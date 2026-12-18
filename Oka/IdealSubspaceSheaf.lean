module

public import Oka.IdealSubspaceCoefficients

/-! Restriction of higher direct images and the higher direct image of the restricted coefficients. -/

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
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable (hE : AnalyticSubset B E)
variable (flat : ∀ y ∈ E, FlatAlong u M y d)
variable (surj : ∀ y ∈ E, Function.Surjective (FlatFamily.beta u M c a b q y))

include a b hf hM hr hE flat surj

theorem closed_change :
    Presents c (Components.along D E) (higher u q (toClosed u d E M)) := by
  have e := zeros_along D hE.closed
  exact local_proj u q c d a b hf hM hr (IdealFamily.analytic D b hE)
    (fun y hy => flat y (e.le hy)) (fun y hy => surj y (e.le hy))

def subspaceIso :
    push (Restriction.map D E) (Restriction.sheaf D c (Parameter.image u M q) E) ≅
      Parameter.image u (closedCoefficients u d E M) q :=
  identify D c (IdealFamily.analytic D b hE) (grauert_on_support u a b hf hM q).1
    (unit_presents D c _ hE.closed)
    (closed_change u q c d a b hf hM hr hE flat surj)

@[reassoc]
theorem subspaceIso_comm :
    Restriction.unit D c (Parameter.image u M q) E ≫
      (subspaceIso u q c d a b hf hM hr hE flat surj).hom = higher u q (toClosed u d E M) :=
  identify_comm D c _ _ _ _

include H in
theorem closed_kernel :
    let _ := over u q M
    let _ := over u q (closedCoefficients u d E M)
    Function.Surjective (ClosedChange.mapH u q (toClosed u d E M)) ∧
      LinearMap.ker (ClosedChange.mapH u q (toClosed u d E M)) =
        kernelClasses u q M (Nullstellensatz.zeroIdeal D E) := by
  have e := zeros_along D hE.closed
  exact exact_ext u q c d a b H hf hM hr (P := Components.along D E)
    (fun y hy => flat y (e.le hy)) (fun y hy => surj y (e.le hy)) _
    (funext (Restriction.vanishing D c H hE hr))
    (closed_coherent u d b hE hM) (closed_presentation u d b hE hM.1)
end Oka.Grauert.IdealFamily
