module

public import Oka.FlatFamilyTest

/-! Analytic failure of base change in a given degree, and local constancy of partial Euler characteristics. -/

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

theorem degree_nonsurjective (q : ℕ) :
    AnalyticSubset B {y | ¬ Function.Surjective (beta u M c a b q y)} :=
  analytic_iff_equations.mpr fun p =>
    (degree_test u c d a b hf hM hc flat hr q p).equations c b hc hr

omit hc in
theorem global_iff (q : ℕ) (p : Y) :
    Function.Bijective (beta u M c a b q p) ↔ Function.Surjective (beta u M c a b q p) :=
  bijective_iff u c d a b hf hM hr p (fun x _ => flat x) q

theorem degree_failure (q : ℕ) :
    AnalyticSubset B {y | ¬ Function.Bijective (beta u M c a b q y)} := by
  simp only [global_iff u c d a b hf hM flat hr]
  exact degree_nonsurjective u c d a b hf hM hc flat hr q

theorem degree_open (q : ℕ) :
    IsOpen {y | Function.Bijective (beta u M c a b q y)} := by
  rw [← isClosed_compl_iff]
  exact (degree_failure u c d a b hf hM hc flat hr q).closed

theorem degree_near (q : ℕ) (p : Y)
    (t : Function.Surjective (beta u M c a b q p)) :
    ∀ᶠ y in 𝓝 p, Function.Bijective (beta u M c a b q y) ∧
      alternating (h u M c b) (q+1) y = alternating (h u M c b) (q+1) p :=
  ((degree_test u c d a b hf hM hc flat hr q p).near c b hc hr t).mono fun y hy =>
    ⟨(global_iff u c d a b hf hM flat hr q y).mpr hy.1,hy.2⟩

theorem partial_near (q : ℕ) (p : Y)
    (t : Function.Surjective (beta u M c a b q p)) :
    ∀ᶠ y in 𝓝 p, partialEuler (h u M c b) q y = partialEuler (h u M c b) q p := by
  have e := euler u c d a b hf hM hc flat hr
  filter_upwards [degree_near u c d a b hf hM hc flat hr q p t,
    (IsLocallyConstant.iff_eventually_eq _).mp e p] with y hy he
  unfold chi at he
  rw [(calculates u c d a b hf hM hc flat y).partial_eq,
    (calculates u c d a b hf hM hc flat p).partial_eq,he,hy.2]
end Oka.Grauert.FlatFamily

