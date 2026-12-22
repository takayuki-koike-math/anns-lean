module

public import Oka.HyperArrowTest

/-! Semicontinuity and analytic jumping for the joint failure of surjectivity and next-degree injectivity of a fibre map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 116000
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
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)
open RegularSequence Hyper.Numeric
variable (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (a₂ : ∀ i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (t' : ProperTerms f L.obj)
variable (b₁ : ∀ y i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (b₂ : ∀ y i, FlatAlong f.lift (L.obj.X i) y X.scalars)

include p l q c

include a₁ a₂ in
theorem adjacent_map_near (m : ℤ) :
    ∀ᶠ z in 𝓝 y, ∀ n < m, hyperCorank f φ z n + hyperNullity f φ z (n+1) ≤
      hyperCorank f φ y n + hyperNullity f φ y (n+1) := by
  simp_rw [← cone_size p l q c]
  exact fibre_near_below (cone_proper p q φ) (cone_coherent l c φ) (cone_flat φ a₁ a₂) m

include b₁ b₂

theorem adjacent_map_jump (n : ℤ) (d : ℕ) :
    AnalyticSubset Y.A {y | d ≤ hyperCorank f φ y n + hyperNullity f φ y (n+1)} := by
  simp_rw [← cone_size p l q c]
  exact fibre_jump (cone_proper p q φ) (cone_coherent l c φ)
    (fun z => cone_flat φ (b₁ z) (b₂ z)) n d

theorem adjacent_failure_below (m : ℤ) :
    AnalyticSubset Y.A {y | ∃ n < m, ¬(Epi ((fibreFunctor f y n).map φ) ∧
      Mono ((fibreFunctor f y (n+1)).map φ))} := by
  simp_rw [← cone_test p l q c]
  have e := profile_jump_below (cone_proper p q φ) (cone_coherent l c φ)
    (fun z => cone_flat φ (b₁ z) (b₂ z)) m (fun w => ∃ n, w n ≠ 0)
    (by rintro v w h ⟨n,k⟩; exact ⟨n,fun l => k (Nat.eq_zero_of_le_zero ((h n).trans_eq l))⟩)
  simpa only [Subtype.exists,mem_Iio,exists_prop,ne_eq] using e
end Oka.Grauert.AnalyticSpace.Cohomology
