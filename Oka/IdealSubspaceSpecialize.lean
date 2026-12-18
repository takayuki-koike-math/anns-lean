module

public import Oka.IdealSubspaceSections

/-! The Leray edge map after changing coefficients equals restriction followed by the comparison on global sections. -/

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

def sectionIso :
    let _ := Restriction.onSection u q c M E
    Restriction.Section u q c M E ≃ₗ[Coeff S ⊤] Sec
      (Parameter.image u (closedCoefficients u d E M) q) ⊤ :=
  onSections (subspaceIso u q c d a b hf hM hr hE flat surj)

theorem sectionIso_specialize (x : (under M).H q) :
    sectionIso u q c d a b hf hM hr hE flat surj (Restriction.specialize u q c M E x) =
      edge u q (closedCoefficients u d E M)
        (ClosedChange.mapH u q (toClosed u d E M) x) := by
  let i := subspaceIso u q c d a b hf hM hr hE flat surj
  change action i.hom ⊤ (action (Restriction.unit D c _ E) ⊤ (edge u q M x)) = _
  rw [action_comp,ClosedChange.edge_map]
  exact congrArg (fun v => action v ⊤ (edge u q M x))
    (subspaceIso_comm u q c d a b hf hM hr hE flat surj)
end Oka.Grauert.IdealFamily
