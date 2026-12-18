module

public import Oka.PivotEuler

/-! Constancy in a single degree is equivalent to base change in two adjacent degrees. -/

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

theorem dimension_iff (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, LocalBase.number u M q c P y = LocalBase.number u M q c P p) ↔
      Function.Surjective (LocalBase.beta u M q c P a p) ∧
        ∀ i, q = i+1 → Function.Surjective (LocalBase.beta u M i c P a p) := by
  refine (constant_degree (calculate u c d a b hf hM hc P flat) hr q p).trans ?_
  constructor
  · rintro ⟨r,t⟩
    refine ⟨(base_iff_alternating u c d a b hf hM hc P flat hr hD q p).mpr t,?_⟩
    rintro i rfl
    exact (base_iff_alternating u c d a b hf hM hc P flat hr hD i p).mpr r
  · rintro ⟨t,r⟩
    refine ⟨?_,(base_iff_alternating u c d a b hf hM hc P flat hr hD q p).mp t⟩
    cases q with
    | zero =>
      exact (IsLocallyConstant.iff_eventually_eq _).mp (euler_family u c d a b hf hM hc P flat hr) p
    | succ i => exact (base_iff_alternating u c d a b hf hM hc P flat hr hD i p).mp (r i rfl)

theorem dimension_succ (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, LocalBase.number u M (q+1) c P y = LocalBase.number u M (q+1) c P p) ↔
      Function.Surjective (LocalBase.beta u M (q+1) c P a p) ∧
        Function.Surjective (LocalBase.beta u M q c P a p) := by
  rw [dimension_iff u c d a b hf hM hc P flat hr hD]
  simp
end Oka.Grauert.Perfect
