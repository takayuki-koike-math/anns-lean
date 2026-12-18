module

public import Oka.FlatFamilyDimension

/-! Grauert's theorem on constant fibre dimension over a reduced, possibly singular, analytic base. -/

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

theorem constant_of_free (q : ℕ) (p : Y) {r : ℕ}
    (l : LocalRank.FreeNear (Parameter.image u M q) p r)
    (t : Function.Surjective (beta u M c a b q p)) :
    ∀ᶠ y in 𝓝 p, h u M c b q y = r := by
  filter_upwards [degree_near u c d a b hf hM hc flat hr q p t,
    LocalRank.FreeNear.eventually _ _ l] with y e w
  exact (size_eq u c d a b hf hM hr y (fun x _ => flat x) q e.1.2).trans
      (LocalRank.size_of_near D c _ y b hc w)

variable (hD : ∀ V, Function.Injective (D.map V))
include hD

theorem constant_comparison (q : ℕ) (p : Y)
    (e : ∀ᶠ y in 𝓝 p, h u M c b q y = h u M c b q p) :
    LocalRank.FreeNear (Parameter.image u M q) p (h u M c b q p) ∧
      Function.Bijective (beta u M c a b q p) := by
  obtain ⟨t,r⟩ := (dimension_iff u c d a b hf hM hc flat hr hD q p).mp e
  exact ⟨rank u c d a b hf hM hc hr p (fun x _ => flat x) q t r,
    (global_iff u c d a b hf hM flat hr q p).mpr t⟩

theorem constant_iff (q : ℕ) (p : Y) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, h u M c b q y = r) ↔
      LocalRank.FreeNear (Parameter.image u M q) p r ∧
        Function.Bijective (beta u M c a b q p) := by
  constructor
  · intro t
    have e := t.self_of_nhds
    subst r
    exact constant_comparison u c d a b hf hM hc flat hr hD q p t
  · exact fun t => constant_of_free u c d a b hf hM hc flat hr q p t.1 t.2.2
end Oka.Grauert.FlatFamily
