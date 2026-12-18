module

public import Oka.IdealSubspaceSpecialize

/-! Sections of the restricted higher direct image are the cohomology of the inverse image, compatibly with specialization. -/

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

include a b hE hM

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem on_closed : moduleSupport (closedCoefficients u d E M) ⊆ f ⁻¹' E :=
  (closed_support u d a b hE hM).le.trans inter_subset_right

include hf

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [SecondCountableTopology Y] in
theorem closed_proper : ProperSupport f (closedCoefficients u d E M) :=
  hf.mono ((closed_support u d a b hE hM).le.trans inter_subset_left)

include hr flat surj H

def toPreimage :
    let _ := Restriction.onSection u q c M E
    let _ := ClosedChange.baseModule u q E (closedCoefficients u d E M)
    Restriction.Section u q c M E ≃ₗ[Coeff S ⊤]
      ClosedChange.onPreimage f E (closedCoefficients u d E M) q := by
  let _ := Restriction.onSection u q c M E
  let _ := over u q (closedCoefficients u d E M)
  let _ := ClosedChange.baseModule u q E (closedCoefficients u d E M)
  exact ((sectionIso u q c d a b hf hM hr hE flat surj).trans
    (leray u q a b H (closed_proper u d a b hf hM hE) (closed_coherent u d b hE hM)).symm).trans
    (ClosedChange.excision u q hE.closed (on_closed u d a b hM hE))

theorem specialize_change (x : (under M).H q) :
    toPreimage u q c d a b H hf hM hr hE flat surj (Restriction.specialize u q c M E x) =
      ClosedChange.excision u q hE.closed (on_closed u d a b hM hE)
        (Sheaf.H.map (Canonical.mapAb (toClosed u d E M)) q x) := by
  let _ := Restriction.onSection u q c M E
  let _ := over u q (closedCoefficients u d E M)
  let _ := ClosedChange.baseModule u q E (closedCoefficients u d E M)
  rw [toPreimage,LinearEquiv.trans_apply,LinearEquiv.trans_apply,sectionIso_specialize]
  exact congrArg (ClosedChange.excision u q hE.closed (on_closed u d a b hM hE))
    ((leray u q a b H (closed_proper u d a b hf hM hE)
      (closed_coherent u d b hE hM)).symm_apply_apply _)
end Oka.Grauert.IdealFamily

