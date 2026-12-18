module

public import Oka.ReducedConstant

/-! One dense open set for all degrees and all point-supported ideals on reduced analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ReducedFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (g : Map A B f) (M : SheafOfModules.{0} A.R) (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : IsProperMap f) (hM : Coherent A.R M)
variable (flat : ∀ x, FlatOver (liftReduced g) M a.scalars x)
include hf hM flat

theorem generic :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ Dense Zᶜ ∧
      ∀ p ∉ Z, ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ) (r : ℕ → ℕ),
        (∀ i ≥ m, r i = 0) ∧
        (∀ i, ImageRank.TrivialOn (higher g M i) V (r i)) ∧
        ∀ y ∈ V, ∀ i, h g M b i y = r i ∧
          ∀ (I : Ideal (StalkRing.stalk B.R y)) (P : LocalAdic.Equations B.R y I)
            (o : P.closedAt (unthick B)) (n : ℕ),
            Function.Bijective (LocalAdic.change (liftReduced g) M i b.scalars y P a o n) :=
  FlatFamily.generic (liftReduced g) M a b (properSupport_of_proper hf M) hM a.scalars flat

theorem exceptional_analytic (q : ℕ) :
    AnalyticSubset B {p | ¬ Function.Bijective (beta g M a b q p)} :=
  FlatFamily.degree_failure (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM
    rfl flat (Atlas.coherent b) q

theorem nonconstant_analytic (q : ℕ) :
    AnalyticSubset B {p | ¬ ∀ᶠ y in 𝓝 p, h g M b q y = h g M b q p} :=
  FlatFamily.change_locus (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM
    rfl flat (Atlas.coherent b) (fun _ _ _ e => e) q

theorem constant_dense (q : ℕ) :
    IsOpen {p | ∀ᶠ y in 𝓝 p, h g M b q y = h g M b q p} ∧
      Dense {p | ∀ᶠ y in 𝓝 p, h g M b q y = h g M b q p} := by
  refine ⟨isClosed_compl_iff.mp (nonconstant_analytic g M a b hf hM flat q).closed,?_⟩
  obtain ⟨Z,_,hd,k⟩ := generic g M a b hf hM flat
  refine hd.mono ?_
  intro y hy
  obtain ⟨V,hv,m,r,_,_,t⟩ := k y hy
  change ∀ᶠ z in 𝓝 y, h g M b q z = h g M b q y
  filter_upwards [V.isOpen.mem_nhds hv] with z hz
  exact (t z hz q).1.trans (t y hv q).1.symm
end Oka.Grauert.ReducedFamily
