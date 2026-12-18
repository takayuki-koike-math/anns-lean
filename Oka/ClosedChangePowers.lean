module

public import Oka.ClosedChangeTheorem

/-! All powers of equations and all equations supported in a good locus, without a dimension hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem of_power {n : ℕ} (h : Vanishes D (mixed l n) p) : Vanishes D l p := by
  intro z hz
  have e := h (z ^ n) (Adic.pow_mem hz n)
  change B.ev ⟨p,trivial⟩ (D.map ⊤ (z ^ n)) = 0 at e
  rw [map_pow,map_pow] at e
  exact eq_zero_of_pow_eq_zero e

include a b hf hM hr

theorem all_powers (l : List (Coeff S ⊤)) (k : ∀ p, Vanishes D l p → FlatAlong u M p d)
    (t : ∀ p, Vanishes D l p → Function.Surjective (FlatFamily.beta u M c a b q p)) (n : ℕ) :
    IsIso (comparison u q M (mixed l n)) :=
  isIso u q c d a b hf hM hr _ (fun y h => k y (of_power y h))
    (fun y h => t y (of_power y h))

include hc flat in
theorem locally (p : Y) (t : Function.Surjective (FlatFamily.beta u M c a b q p)) :
    ∀ᶠ y in 𝓝 p, ∀ l : List (Coeff S ⊤),
      Function.Bijective (morph c y (comparison u q M l)) := by
  filter_upwards [FlatFamily.degree_near u c d a b hf hM hc flat hr q p t] with y hy
  exact at_point u q c y d a b hf hM hr (fun x _ => flat x) hy.1.2
end Oka.Grauert.ClosedChange

