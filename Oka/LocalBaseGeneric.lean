module

public import Oka.LocalBaseLoci

/-! A single dense open subset works for every degree and every choice of local regular parameters over a reduced base. -/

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
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T (unthick B) g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (P : Family (unthick B)) (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)

include a b hf hM

theorem dense : Dense (exceptional u M q)ᶜ :=
  (ImageRank.dense_open u M a b hf hM).2.mono (compl_subset_compl.mpr (exceptional_le u M q))

include k

theorem comparison_locus :
    {y | ∀ i ≥ q, Function.Bijective (beta u M i b.scalars P a y)} =
      (exceptional u M q)ᶜ := by
  ext y
  exact (tail_iff u M q b.scalars y P a b hf hM d k).symm

theorem generic :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ Dense Zᶜ ∧
      ∀ p ∉ Z, ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ) (r : ℕ → ℕ),
        (∀ i ≥ m, r i = 0) ∧
        (∀ i, ImageRank.TrivialOn (Parameter.image u M i) V (r i)) ∧
        ∀ y ∈ V, ∀ (Q : Family (unthick B)) (i : ℕ),
          Function.Bijective (beta u M i b.scalars Q a y) ∧
          number u M i b.scalars Q y = r i := by
  refine ⟨_,ImageRank.reduced_analytic u M a b hf hM,(ImageRank.dense_open u M a b hf hM).2,?_⟩
  intro y hy
  obtain ⟨V,hv,m,r,e,w⟩ := ImageRank.trivialize u M y a b hf hM hy
  refine ⟨V,hv,m,r,e,w,?_⟩
  intro z hz Q i
  have t (j : ℕ) : LocalRank.FreeNear (Parameter.image u M j) z (r j) := ⟨V,hz,w j⟩
  have g := (outside u M i z).mpr fun j _ => ⟨_,t j⟩
  exact ⟨(tail_iff u M i b.scalars z Q a b hf hM d k).mp g _ le_rfl,
    (numbers u M i b.scalars z Q a b hf hM d k g).trans
      (LocalRank.size_of_near (unthick B) b.scalars _ z b rfl (t i))⟩
end Oka.Grauert.LocalBase
