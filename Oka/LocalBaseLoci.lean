module

public import Oka.LocalBaseConstancy

/-! Analytic failure loci, boundary jump sets and the common open set for all cohomology groups in a tail. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Family D)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b hf hM k hc

theorem failure_analytic (hS : Coherent S (SheafOfModules.unit S)) :
    AnalyticSubset B {y | ∃ i ≥ q, ¬ Function.Surjective (beta u M i c P a y)} := by
  have e : exceptional u M q = {y | ∃ i ≥ q, ¬ Function.Surjective (beta u M i c P a y)} := by
    ext y
    exact failure u M q c y (P.equations y) a b hf hM d (P.only y) (P.regular y)
      (fun x _ => k x)
  exact e ▸ LocalBase.analytic u M q c a b hf hM hc hS

theorem jumps (n : ℕ) :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ ∀ y ∉ exceptional u M q,
      (y ∈ Z ↔ n ≤ number u M q c P y) := by
  refine ⟨_,LocalRank.analytic D c _ b hc (grauert_on_support u a b hf hM q) n,?_⟩
  intro y hy
  rw [numbers u M q c y P a b hf hM d k hy]
  rfl

theorem global_usc (h : ∀ y, y ∉ exceptional u M q) :
    UpperSemicontinuous (number u M q c P) := by
  have eq : number u M q c P = LocalRank.size D c (Parameter.image u M q) :=
    funext fun y => numbers u M q c y P a b hf hM d k (h y)
  rw [eq]
  exact LocalRank.semicontinuity D c _ b hc (grauert_on_support u a b hf hM q)

theorem boundary (h : ∀ i > q, number u M i c P p = 0) :
    Function.Bijective (beta u M q c P a p) ∧
      ∀ᶠ y in 𝓝 p, number u M q c P y ≤ number u M q c P p ∧
        (∀ i > q, number u M i c P y = 0) ∧
        ∀ i ≥ q, Function.Bijective (beta u M i c P a y) := by
  have w := zero_above u M q c p P a b hf hM d k hc h
  refine ⟨(tail_iff u M q c p P a b hf hM d k).mp w _ le_rfl,?_⟩
  filter_upwards [upper u M q c p P a b hf hM d k hc w,
    near_zero u M q c p P a b hf hM d k hc h,neighbours u M q p a b hf hM w] with y e t z
  exact ⟨e,t,(tail_iff u M q c y P a b hf hM d k).mp z⟩
end Oka.Grauert.LocalBase
