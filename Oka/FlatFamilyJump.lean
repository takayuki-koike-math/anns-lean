module

public import Oka.FlatFamilyConstant

/-! Analytic nonconstancy locus and the local minimum criterion on a reduced base. -/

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

theorem change_locus (q : ℕ) :
    AnalyticSubset B {p | ¬ ∀ᶠ y in 𝓝 p, h u M c b q y =
      h u M c b q p} := by
  have s := degree_nonsurjective u c d a b hf hM hc flat hr
  cases q with
  | zero =>
    convert s 0 using 1
    ext p
    simp [dimension_iff u c d a b hf hM hc flat hr hD]
  | succ q =>
    have r : AnalyticSubset B ({p | ¬ Function.Surjective (beta u M c a b (q+1) p)} ∪
        {p | ¬ Function.Surjective (beta u M c a b q p)}) :=
      analytic_iff_equations.mpr fun p =>
        (analytic_iff_equations.mp (s (q+1)) p).union (analytic_iff_equations.mp (s q) p)
    convert r using 1
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_union,dimension_succ u c d a b hf hM hc flat hr hD]
    tauto

theorem minimum (q : ℕ) (p : Y) (e : ∀ᶠ y in 𝓝 p, h u M c b q p ≤ h u M c b q y) :
    LocalRank.FreeNear (Parameter.image u M q) p (h u M c b q p) ∧
      Function.Bijective (beta u M c a b q p) := by
  apply constant_comparison u c d a b hf hM hc flat hr hD q p
  have ho := (jump u c d a b hf hM hc flat hr q (h u M c b q p + 1)).closed.isOpen_compl
  have hp : p ∈ {y | h u M c b q p + 1 ≤ h u M c b q y}ᶜ := Nat.not_succ_le_self _
  filter_upwards [ho.mem_nhds hp,e] with y hy he
  have t : ¬ h u M c b q p + 1 ≤ h u M c b q y := hy
  omega
end Oka.Grauert.FlatFamily
