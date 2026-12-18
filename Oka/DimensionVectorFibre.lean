module

public import Oka.DimensionVectorMinimum

/-! Analytic jump conditions on any collection of degrees, and finiteness of all dimension sequences over compact sets. -/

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

variable (M) in
abbrev values (p : Y) (q : ℕ) := ClosedFibre.h u M c d q p

variable (M) in
abbrev count (w : ℕ → ℕ) (p : Y) := weighted w (values u M c d p)

include a b hf hM hc flat

theorem finite (p : Y) : ∃ m, Ends (values u M c d p) m := by
  obtain ⟨m,t⟩ := ClosedFibre.finite_sum u c d a b hf hM hc flat p
  exact ⟨m,t.self_of_nhds.1⟩

include hr

theorem compact {K : Set Y} (k : IsCompact K) :
    (values u M c d '' K).Finite :=
  Ends.finite_values (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr) k

theorem locus (t : ∀ x y : Y, values u M c d x ≤ values u M c d y → x ∈ E → y ∈ E) :
    AnalyticSubset B E :=
  analytic (h := values u M c d) (ClosedFibre.jump u c d a b hf hM hc flat hr)
    (finite u c d a b hf hM hc flat) (ClosedFibre.bounded u c d a b hf hM hc flat hr) t

theorem jump (w : ℕ → ℕ) (k : ℕ) : AnalyticSubset B {y | k ≤ count u M c d w y} :=
  weighted_jump (h := values u M c d) w (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr)
    (ClosedFibre.jump u c d a b hf hM hc flat hr) k

theorem semicontinuous (w : ℕ → ℕ) : UpperSemicontinuous (count u M c d w) :=
  upper (h := values u M c d) w (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr)
    (ClosedFibre.jump u c d a b hf hM hc flat hr)
end Oka.Grauert.DimensionVector
