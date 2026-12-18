module

public import Oka.PairedJumpParity

/-! Canonical adjacent jumps of the actual closed-fibre cohomology and their relation with specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector RegularSequence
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
abbrev defect (p y : Y) := gap (ClosedFibre.h u M c d) p y

include a b hf hM hc flat hr

theorem paired (p : Y) :
    ∀ᶠ y in 𝓝 p, Pattern (values u M c d p) (values u M c d y) (defect u M c d p y) :=
  near (ClosedFibre.calculates u c d a b hf hM hc flat)
    hr (ClosedFibre.euler u c d a b hf hM hc flat hr) p

theorem parity (p : Y) :
    ∀ᶠ y in 𝓝 p,
      let k := size (defect u M c d p y)
      count u M c d even p = count u M c d even y + k ∧
      count u M c d odd p = count u M c d odd y + k ∧
      total u M c d p = total u M c d y + 2 * k := by
  rw [total_eq]
  exact (paired u c d a b hf hM hc flat hr p).mono fun _ r =>
    r.parity (DimensionVector.finite u c d a b hf hM hc flat p).choose_spec

theorem partial_formula (p : Y) :
    ∀ᶠ y in 𝓝 p, ∀ q, (defect u M c d p y (q+1) : ℤ) =
      partialEuler (ClosedFibre.h u M c d) q p - partialEuler (ClosedFibre.h u M c d) q y := by
  have r := ClosedFibre.calculates u c d a b hf hM hc flat
  have z := ClosedFibre.euler u c d a b hf hM hc flat hr
  filter_upwards [simultaneous r hr p,(IsLocallyConstant.iff_eventually_eq _).mp z p] with y t e q
  unfold ClosedFibre.chi at e
  rw [(r p).partial_eq,(r y).partial_eq,e,add_sub_add_left_eq_sub]
  exact t (q+1)

include hD in
theorem zero_iff (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, defect u M c d p y (q+1) = 0) ↔ TraceChange.Good u q p d M := by
  rw [← ClosedFibre.partial_constant_iff u c d a b hf hM hc flat hr hD q p]
  apply eventually_congr
  filter_upwards [partial_formula u c d a b hf hM hc flat hr p] with y e
  have v := e q
  omega
end Oka.Grauert.PairedJump
