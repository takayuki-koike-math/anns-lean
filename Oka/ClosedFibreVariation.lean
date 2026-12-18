module

public import Oka.IsolatedRank

/-! Dimensions on the closed fibre defined by the quotient sheaf, and their local calculation by finite complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S)) (hD : ∀ V, Function.Injective (D.map V))

variable (M) in
abbrev H (q : ℕ) (p : Y) := TraceBase.H u q c p d M

variable (M) in
abbrev h (q : ℕ) (p : Y) := TraceBase.h u q c p d M

variable (M) in
abbrev chi := Perfect.euler (h u M c d)

include a b hf
omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem dimensions : h u M c d = FlatFamily.h u M c b :=
  funext fun q => funext fun p => TraceBase.dimension u q c p d a b hf

include hM hc flat

theorem calculates (p : Y) : Calculates D c (h u M c d) p := by
  rw [dimensions u c d a b hf]
  exact FlatFamily.calculates u c d a b hf hM hc flat p

theorem finite_sum (p : Y) :
    ∃ m, ∀ᶠ y in 𝓝 p, (∀ i ≥ m, h u M c d i y = 0) ∧
      chi u M c d y = ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (h u M c d i y : ℤ) := by
  obtain ⟨m,w⟩ := (calculates u c d a b hf hM hc flat p).bound
  exact ⟨m,w.mono fun _ e => ⟨e,Perfect.euler_sum e⟩⟩

include hr

theorem upper (q : ℕ) : UpperSemicontinuous (h u M c d q) :=
  (Calculates.consequences (calculates u c d a b hf hM hc flat) hr q).1

theorem jump (q k : ℕ) : AnalyticSubset B {p | k ≤ h u M c d q p} :=
  (Calculates.consequences (calculates u c d a b hf hM hc flat) hr q).2 k
end Oka.Grauert.ClosedFibre
