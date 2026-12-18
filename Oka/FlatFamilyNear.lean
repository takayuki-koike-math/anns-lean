module

public import Oka.FlatFamilyLocus

/-! Neighbourhood control in a fixed degree, simultaneously for arbitrary thickenings at each nearby point. -/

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
include a b hf hM hc flat hr

theorem dimension_zero_near (p : Y)
    (t : Function.Surjective (beta u M c a b 0 p)) :
    ∀ᶠ y in 𝓝 p, h u M c b 0 y = h u M c b 0 p := by
  apply (constant_degree (calculates u c d a b hf hM hc flat) hr 0 p).mpr
  exact ⟨(IsLocallyConstant.iff_eventually_eq _).mp (euler u c d a b hf hM hc flat hr) p,
    (degree_near u c d a b hf hM hc flat hr 0 p t).mono fun _ e => e.2⟩

theorem dimension_near (q : ℕ) (p : Y)
    (r : Function.Surjective (beta u M c a b q p))
    (t : Function.Surjective (beta u M c a b (q+1) p)) :
    ∀ᶠ y in 𝓝 p, h u M c b (q+1) y = h u M c b (q+1) p := by
  apply (constant_degree (calculates u c d a b hf hM hc flat) hr (q+1) p).mpr
  exact ⟨(degree_near u c d a b hf hM hc flat hr q p r).mono fun _ e => e.2,
    (degree_near u c d a b hf hM hc flat hr (q+1) p t).mono fun _ e => e.2⟩

theorem powers_near (q : ℕ) (p : Y)
    (t : Function.Surjective (beta u M c a b q p)) :
    ∀ᶠ y in 𝓝 p, ∀ (I : Ideal (stalk S y)) (P : Equations S y I) (only : P.closedAt D)
      (n : ℕ), Function.Bijective (LocalAdic.change u M q c y P a only n) := by
  filter_upwards [degree_near u c d a b hf hM hc flat hr q p t] with y hy
  intro I
  exact change_powers u c d a b hf hM hr y (fun x _ => flat x) q hy.1.2

theorem tail_near (q : ℕ) (p : Y)
    (t : ∀ i ≥ q, Function.Surjective (beta u M c a b i p)) :
    ∀ᶠ y in 𝓝 p, ∀ i ≥ q, ∀ (I : Ideal (stalk S y)) (P : Equations S y I)
      (only : P.closedAt D) (n : ℕ), Function.Bijective (LocalAdic.change u M i c y P a only n) := by
  have e := (tail_onto u c d a b hf hM hr p (fun x _ => flat x) q).mpr t
  have ho := (LocalBase.analytic u M q c a b hf hM hc hr).closed.isOpen_compl
  filter_upwards [ho.mem_nhds e] with y hy
  exact (tail_powers u c d a b hf hM hr y (fun x _ => flat x) q).mp hy
end Oka.Grauert.FlatFamily
