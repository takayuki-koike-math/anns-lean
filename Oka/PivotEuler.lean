module

public import Oka.PivotTest
public import Oka.DegreeAdjacent

/-! Equivalent numerical criteria for single-degree cohomology and base change on a reduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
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
variable (P : LocalBase.Family D) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (hD : ∀ V, Function.Injective (D.map V))

include a b hf hM hc flat hr hD

theorem base_iff_alternating (q : ℕ) (p : Y) :
    Function.Surjective (LocalBase.beta u M q c P a p) ↔
      ∀ᶠ y in 𝓝 p, alternating (dimensions u c M P) (q+1) y =
        alternating (dimensions u c M P) (q+1) p :=
  (bijective_iff u c d a b hf hM P flat q p).symm.trans
    ((degree_test u c d a b hf hM hc P flat hr q p).iff_constant c b hc hD hr)

theorem base_of_partial_minimum (q : ℕ) (p : Y)
    (m : ∀ᶠ y in 𝓝 p, partialEuler (dimensions u c M P) q p ≤ partialEuler (dimensions u c M P) q y) :
    Function.Surjective (LocalBase.beta u M q c P a p) := by
  refine ((degree_test u c d a b hf hM hc P flat hr q p).of_minimum c b hc hD ?_).2
  have e := euler_family u c d a b hf hM hc P flat hr
  filter_upwards [m,(IsLocallyConstant.iff_eventually_eq _).mp e p] with y hy he
  rw [(calculate u c d a b hf hM hc P flat y).partial_eq,(calculate u c d a b hf hM hc P flat p).partial_eq,he] at hy
  exact le_of_add_le_add_left hy

theorem base_iff_partial (q : ℕ) (p : Y) :
    Function.Surjective (LocalBase.beta u M q c P a p) ↔
      ∀ᶠ y in 𝓝 p, partialEuler (dimensions u c M P) q y = partialEuler (dimensions u c M P) q p :=
  ⟨partial_near u c d a b hf hM hc P flat hr q p,fun h =>
    base_of_partial_minimum u c d a b hf hM hc P flat hr hD q p (h.mono fun _ t => t.ge)⟩
end Oka.Grauert.Perfect
