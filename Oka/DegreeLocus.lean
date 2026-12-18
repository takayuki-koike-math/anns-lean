module

public import Oka.DegreeTest

/-! An analytic exceptional set and openness of base change in each individual degree, with no hypothesis on higher degrees. -/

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

include a b hf hM flat hc hr

theorem degree_failure (q : ℕ) :
    AnalyticSubset B {y | ¬ Function.Bijective (LocalBase.beta u M q c P a y)} :=
  analytic_iff_equations.mpr fun p =>
    (degree_test u c d a b hf hM hc P flat hr q p).equations c b hc hr

theorem degree_nonsurjective (q : ℕ) :
    AnalyticSubset B {y | ¬ Function.Surjective (LocalBase.beta u M q c P a y)} := by
  simp only [← bijective_iff u c d a b hf hM P flat q]
  exact degree_failure u c d a b hf hM hc P flat hr q

theorem degree_open (q : ℕ) :
    IsOpen {y | Function.Bijective (LocalBase.beta u M q c P a y)} := by
  rw [← isClosed_compl_iff]
  exact (degree_failure u c d a b hf hM hc P flat hr q).closed

theorem degree_near (q : ℕ) (p : Y)
    (t : Function.Surjective (LocalBase.beta u M q c P a p)) :
    ∀ᶠ y in 𝓝 p, Function.Bijective (LocalBase.beta u M q c P a y) ∧
      alternating (dimensions u c M P) (q+1) y = alternating (dimensions u c M P) (q+1) p :=
  (degree_test u c d a b hf hM hc P flat hr q p).near c b hc hr
    ((bijective_iff u c d a b hf hM P flat q p).mpr t)

theorem partial_near (q : ℕ) (p : Y)
    (t : Function.Surjective (LocalBase.beta u M q c P a p)) :
    ∀ᶠ y in 𝓝 p, partialEuler (dimensions u c M P) q y = partialEuler (dimensions u c M P) q p := by
  have e := euler_family u c d a b hf hM hc P flat hr
  filter_upwards [degree_near u c d a b hf hM hc P flat hr q p t,
    (IsLocallyConstant.iff_eventually_eq _).mp e p] with y hy he
  rw [(calculate u c d a b hf hM hc P flat y).partial_eq,
    (calculate u c d a b hf hM hc P flat p).partial_eq,he,hy.2]
end Oka.Grauert.Perfect
