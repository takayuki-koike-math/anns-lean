module

public import Oka.FibreLevelsHeight

/-! Relative analytic levels of the complete cohomology dimension sequence on an arbitrary analytic subset of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase ProperBase _root_.Oka.Grauert.Perfect DimensionVector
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
abbrev levels (E : Set Y) := level (values u M c d) E

variable (M) in
abbrev layers (E : Set Y) := layer (values u M c d) E

include a b hf hM hc flat hr

theorem analytic_condition (gE : AnalyticSubset B E) (F : Set (ℕ → ℕ)) :
    AnalyticSubset B (closure (E ∩ values u M c d ⁻¹' F)) :=
  closed_union (h := values u M c d) (ClosedFibre.jump u c d a b hf hM hc flat hr)
    (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr) b gE F

theorem all_levels (gE : AnalyticSubset B E) (n : ℕ) :
    AnalyticSubset B (levels u M c d E n) ∧ IsLocallyClosed (layers u M c d E n) ∧
      closure (layers u M c d E n) = levels u M c d E n := by
  have j : ∀ i k, AnalyticSubset B {y | k ≤ values u M c d y i} :=
    ClosedFibre.jump u c d a b hf hM hc flat hr
  have e := finite u c d a b hf hM hc flat
  have t := ClosedFibre.bounded u c d a b hf hM hc flat hr
  exact ⟨analytic_level j e t b gE n,layer_locally_closed j e t b gE n,
    layer_dense j e t b gE n⟩

theorem partition (E : Set Y) :
    LocallyFinite (layers u M c d E) ∧
      ∀ p ∈ E, ∃! n, p ∈ layers u M c d E n :=
  ⟨locally_finite_layers (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr) E,
    fun _ hp => unique_layer (finite u c d a b hf hM hc flat)
      (ClosedFibre.bounded u c d a b hf hM hc flat hr) hp⟩

theorem total_bound {n : ℕ} {p : Y} (hp : p ∈ levels u M c d E n) :
    n ≤ total u M c d p := by
  rw [total_eq]
  exact height (total_step (finite u c d a b hf hM hc flat)
    (ClosedFibre.bounded u c d a b hf hM hc flat hr)) hp

include hD in
theorem first : levels u M c d univ 1 = ImageRank.singular u M := by
  ext p
  have t := ClosedFibre.simultaneous u c d a b hf hM hc flat hr hD p
  change (p ∈ (univ : Set Y) ∧ ¬ ∀ᶠ y in 𝓝 p, y ∈ (univ : Set Y) →
    values u M c d y = values u M c d p) ↔ _
  simp only [mem_univ,true_and,true_implies,funext_iff,DimensionVector.values,t,not_not]
end Oka.Grauert.FibreLevels
