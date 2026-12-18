module

public import Oka.ClosedFibreVariation
public import Oka.FlatFamilyPartial
public import Oka.FlatFamilyJump
public import Oka.FlatFamilyHighest
public import Oka.FlatFamilySimultaneous

/-! Euler characteristic and the partial Euler characteristic of the actual closed-fibre cohomology. -/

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

include a b hf hM hc flat hr

theorem euler : IsLocallyConstant (chi u M c d) := by
  unfold chi
  rw [dimensions u c d a b hf]
  exact FlatFamily.euler u c d a b hf hM hc flat hr

theorem partial_upper (q : ℕ) : UpperSemicontinuous (partialEuler (h u M c d) q) :=
  Perfect.partial_upper (calculates u c d a b hf hM hc flat) hr (euler u c d a b hf hM hc flat hr) q

theorem partial_jump (q : ℕ) (j : ℤ) :
    AnalyticSubset B {y | j ≤ partialEuler (h u M c d) q y} :=
  Perfect.partial_jump (calculates u c d a b hf hM hc flat) hr (euler u c d a b hf hM hc flat hr) q j

include hD

theorem partial_constant_iff (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, partialEuler (h u M c d) q y = partialEuler (h u M c d) q p) ↔
      TraceChange.Good u q p d M := by
  rw [dimensions u c d a b hf]
  exact (FlatFamily.base_iff_partial u c d a b hf hM hc flat hr hD q p).symm.trans
    (TraceBase.good u q c p d a b hf)

theorem partial_minimum_iff (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, partialEuler (h u M c d) q p ≤ partialEuler (h u M c d) q y) ↔
      ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  rw [← TraceIdeal.test u q c p d a b hf hM hr (fun x _ => flat x)]
  refine ⟨fun e => ?_,fun h => ((partial_constant_iff u c d a b hf hM hc flat hr hD q p).mpr h).mono
    (fun _ t => t.ge)⟩
  rw [dimensions u c d a b hf] at e
  exact (TraceBase.good u q c p d a b hf).mp
    (FlatFamily.base_of_partial_minimum u c d a b hf hM hc flat hr hD q p e)
end Oka.Grauert.ClosedFibre
