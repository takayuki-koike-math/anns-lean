module

public import Oka.DimensionVectorFibre

/-! One numerical test for local freeness and universal base change in any selected set of degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVector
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

include a b hf hM hc flat hr

theorem count_minimum (w : ℕ → ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔
      ∀ q, 0 < w q → ∀ᶠ y in 𝓝 p, ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q p :=
  (minimum (h := values u M c d) w (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr) p).trans
      (separate w (finite u c d a b hf hM hc flat)
        (ClosedFibre.bounded u c d a b hf hM hc flat hr) p)

include hD

theorem selected (w : ℕ → ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔
       ∀ q, 0 < w q → LocalRank.FreeNear (Parameter.image u M q) p (ClosedFibre.h u M c d q p) ∧
        ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  rw [count_minimum u c d a b hf hM hc flat hr]
  exact forall_congr' fun q => forall_congr' fun _ =>
    ClosedFibre.universal_iff u c d a b hf hM hc flat hr hD q p _

theorem positive (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔ p ∉ ImageRank.singular u M := by
  rw [← ClosedFibre.simultaneous u c d a b hf hM hc flat hr hD p]
  refine (minimum (h := values u M c d) w (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr) p).trans ?_
  exact ⟨fun t => t.mono fun _ r i => r i (hw i),fun t => t.mono fun _ r i _ => r i⟩
end Oka.Grauert.DimensionVector
