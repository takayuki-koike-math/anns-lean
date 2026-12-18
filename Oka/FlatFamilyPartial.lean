module

public import Oka.FlatFamilyOrder
public import Oka.PivotTest

/-! On a reduced base, even a local minimum of the partial Euler characteristic detects surjectivity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (hD : ∀ V, Function.Injective (D.map V))
include a b hf hM hc flat hr hD

theorem base_iff_alternating (q : ℕ) (p : Y) :
    Function.Surjective (beta u M c a b q p) ↔
      ∀ᶠ y in 𝓝 p, alternating (h u M c b) (q+1) y =
        alternating (h u M c b) (q+1) p :=
  (degree_test u c d a b hf hM hc flat hr q p).iff_constant c b hc hD hr

theorem base_of_partial_minimum (q : ℕ) (p : Y)
    (m : ∀ᶠ y in 𝓝 p, partialEuler (h u M c b) q p ≤ partialEuler (h u M c b) q y) :
    Function.Surjective (beta u M c a b q p) := by
  refine (degree_test u c d a b hf hM hc flat hr q p).of_minimum c b hc hD ?_
  have e := euler u c d a b hf hM hc flat hr
  filter_upwards [m,(IsLocallyConstant.iff_eventually_eq _).mp e p] with y hy he
  unfold chi at he
  rw [(calculates u c d a b hf hM hc flat y).partial_eq,(calculates u c d a b hf hM hc flat p).partial_eq,he] at hy
  exact le_of_add_le_add_left hy

theorem base_iff_partial (q : ℕ) (p : Y) :
    Function.Surjective (beta u M c a b q p) ↔
      ∀ᶠ y in 𝓝 p, partialEuler (h u M c b) q y = partialEuler (h u M c b) q p :=
  ⟨partial_near u c d a b hf hM hc flat hr q p,fun h =>
    base_of_partial_minimum u c d a b hf hM hc flat hr hD q p (h.mono fun _ t => t.ge)⟩
end Oka.Grauert.FlatFamily
