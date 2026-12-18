module

public import Oka.HyperRelativeStalk

/-! Stability under forming a cone for pointwise relative flatness and for local finiteness of projected supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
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

include a₁ a₂ in
theorem cone_flat (i : ℤ) : FlatAlong f.lift ((arrowCone φ).obj.X i) y X.scalars := by
  intro x h
  exact (Generic.flat_of_iso (arrowConeTerm φ i) x).mpr
    (flatOver_sum x (a₁ (i+1) x h) (a₂ i x h))

include t t' in
theorem cone_terms : ProperTerms f (arrowCone φ).obj := by
  refine ⟨cone_proper t.proper t'.proper φ, cone_coherent t.coherent t'.coherent φ,?_⟩
  intro z
  obtain ⟨U,u,h⟩ := t.locally_finite.comp_injective
    (g := fun i : ℤ => i+1) (fun _ _ e => add_right_cancel e) z
  obtain ⟨V,v,b⟩ := t'.locally_finite z
  refine ⟨U ∩ V,inter_mem u v,(h.union b).subset ?_⟩
  rintro i ⟨_,⟨x,l,rfl⟩,r,w⟩
  rw [cone_term_support] at l
  rcases l with l|l
  · exact Or.inl ⟨_,⟨x,l,rfl⟩,r⟩
  · exact Or.inr ⟨_,⟨x,l,rfl⟩,w⟩
end Oka.Grauert.AnalyticSpace.Cohomology
