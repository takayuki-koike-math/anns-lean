module

public import Oka.HyperFinitePrefix

/-! Fibre finiteness, jump loci and the adjacent-pair formula under finite-interval assumptions only. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a₀ : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k)
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
open CurveSelection
variable (b' : ∀ z i, FlatAlong f.lift (K.obj.X i) z X.scalars)
open Hyper.Numeric
variable {r u : ℤ} [K.obj.IsStrictlyGE r]
variable (w : IntervalTerms f K r u) (v : IntervalFlat f K r u y)
variable (q : ∀ z, IntervalFlat f K r u z)

include w

theorem interval_finite (h : n < u) (z : Y) :
    FiniteDimensional ℂ ↥(fibreGroup f K z n) := by
  have c := w.proper
  let _ := fibre_finite_each c.proper c.coherent z n
  let d := (fibrePrefixIso f K z u n h).symm.toLinearEquiv
  exact Module.Finite.of_surjective d.toLinearMap d.surjective

include v in
theorem interval_near :
    ∀ᶠ z in 𝓝 y, ∀ n < u, fibreSize f K z n ≤ fibreSize f K y n := by
  filter_upwards [fibre_near_all w.proper v.prefix] with z e n b
  rw [prefix_size f K y u n b,prefix_size f K z u n b]
  exact e n

include q in
theorem interval_jump (h : n < u) (b : ℕ) :
    AnalyticSubset Y.A {z | b ≤ fibreSize f K z n} := by
  have e := w.proper
  simp_rw [fun z => prefix_size f K z u n h]
  exact fibre_jump e.proper e.coherent (fun z => (q z).prefix) n b

include v in
theorem interval_pairs :
    ∀ᶠ z in 𝓝 y, ∃ d : ℤ → ℕ, (∀ i < r, d i = 0) ∧
      ∀ i ∈ Set.Ico r u, fibreSize f K y i = fibreSize f K z i + d (i-1) + d i := by
  let _ := prefix_ge K r u
  filter_upwards [near_morse w.proper v.prefix r] with z e
  obtain ⟨d,k,h⟩ := e
  refine ⟨d,k,fun i b => ?_⟩
  rw [prefix_size f K y u i b.2,prefix_size f K z u i b.2]
  exact h i b.1
end Oka.Grauert.AnalyticSpace.Cohomology
