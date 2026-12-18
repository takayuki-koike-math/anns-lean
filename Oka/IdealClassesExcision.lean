module

public import Oka.IdealClassesEquiv

/-! Excision to the inverse image of the closed zero locus, preserving the multiplicities of the coefficient quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

theorem over_zeros (a : Atlas A) (b : Atlas B) (hN : N.IsFiniteType)
    (h : Presents d (pulled u P) v) :
    moduleSupport N ⊆ f ⁻¹' zeros P :=
  (h.support d hN).trans (zeros_pulled u P a b).le

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))

variable (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
variable (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y))
include a b H hf hM hr flat surj

variable (l : Local P) (hN : Coherent R N) (h : Presents d (pulled u P) v)
include l hN h

def onZeros :
    let _ := over u q M
    let _ := ClosedChange.baseModule u q (zeros P) N
    ((under M).H q ⧸ kernelClasses u q M (sections P)) ≃ₗ[Coeff S ⊤]
      ClosedChange.onPreimage f (zeros P) N q := by
  let _ := over u q M
  let _ := over u q N
  let _ := ClosedChange.baseModule u q (zeros P) N
  exact (classEquiv u q c d a b H hf hM hr flat surj l hN h).trans
    (ClosedChange.excision u q (l.analytic D b).closed (over_zeros u d a b hN.1 h))

theorem extend (z : ClosedChange.onPreimage f (zeros P) N q) :
    ∃ x : (under M).H q,
      ClosedChange.excision u q (l.analytic D b).closed (over_zeros u d a b hN.1 h)
        (Sheaf.H.map (Canonical.mapAb v) q x) = z := by
  obtain ⟨y,rfl⟩ := (ClosedChange.excision u q (l.analytic D b).closed
    (over_zeros u d a b hN.1 h)).surjective z
  obtain ⟨x,rfl⟩ := (IdealFamily.exact u q c d a b H hf hM hr flat surj l hN h).1 y
  exact ⟨x,rfl⟩
end Oka.Grauert.IdealFamily

