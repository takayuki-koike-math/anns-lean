module

public import Oka.DegreeLocus

/-! Two neighbouring surjections force a locally constant fibre dimension. -/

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

include a b hf hM hc flat hr

theorem dimension_zero_near (p : Y)
    (t : Function.Surjective (LocalBase.beta u M 0 c P a p)) :
    ∀ᶠ y in 𝓝 p, LocalBase.number u M 0 c P y = LocalBase.number u M 0 c P p := by
  apply (constant_degree (calculate u c d a b hf hM hc P flat) hr 0 p).mpr
  exact ⟨(IsLocallyConstant.iff_eventually_eq _).mp (euler_family u c d a b hf hM hc P flat hr) p,
    (degree_near u c d a b hf hM hc P flat hr 0 p t).mono fun _ e => e.2⟩

theorem dimension_near (q : ℕ) (p : Y)
    (r : Function.Surjective (LocalBase.beta u M q c P a p))
    (t : Function.Surjective (LocalBase.beta u M (q+1) c P a p)) :
    ∀ᶠ y in 𝓝 p, LocalBase.number u M (q+1) c P y = LocalBase.number u M (q+1) c P p := by
  apply (constant_degree (calculate u c d a b hf hM hc P flat) hr (q+1) p).mpr
  exact ⟨(degree_near u c d a b hf hM hc P flat hr q p r).mono fun _ e => e.2,
    (degree_near u c d a b hf hM hc P flat hr (q+1) p t).mono fun _ e => e.2⟩
end Oka.Grauert.Perfect
