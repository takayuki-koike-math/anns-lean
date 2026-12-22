module

public import Oka.HyperArrowBounds

/-! One-sided dimension conditions for persistence of monomorphisms and epimorphisms, and lower semicontinuity of the image rank. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 109000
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
open CurveSelection
variable (n : ℤ)
variable (h₁ : ∀ᶠ z in 𝓝 y, fibreSize f K z n = fibreSize f K y n)
variable (h₂ : ∀ᶠ z in 𝓝 y, fibreSize f L z n = fibreSize f L y n)

include p l q c a₁ a₂

include h₁ in
theorem corank_near : ∀ᶠ z in 𝓝 y, hyperCorank f φ z n ≤ hyperCorank f φ y n := by
  filter_upwards [h₁,corank_bound_near p l q c φ a₁ a₂ n] with z h w
  omega

include h₂ in
theorem nullity_near : ∀ᶠ z in 𝓝 y, hyperNullity f φ z n ≤ hyperNullity f φ y n := by
  filter_upwards [h₂,nullity_bound_near p l q c φ a₁ a₂ n] with z h w
  omega

include h₁ in
theorem hyper_epi_near (e : Epi ((fibreFunctor f y n).map φ)) :
    ∀ᶠ z in 𝓝 y, Epi ((fibreFunctor f z n).map φ) := by
  filter_upwards [corank_near p l q c φ a₁ a₂ n h₁] with z h
  exact (hyper_epi_iff q c φ z n).mpr (Nat.eq_zero_of_le_zero
    (h.trans_eq ((hyper_epi_iff q c φ y n).mp e)))

include h₂ in
theorem hyper_mono_near (e : Mono ((fibreFunctor f y n).map φ)) :
    ∀ᶠ z in 𝓝 y, Mono ((fibreFunctor f z n).map φ) := by
  filter_upwards [nullity_near p l q c φ a₁ a₂ n h₂] with z h
  exact (hyper_mono_iff p l φ z n).mpr (Nat.eq_zero_of_le_zero
    (h.trans_eq ((hyper_mono_iff p l φ y n).mp e)))

include h₁ h₂

theorem hyper_rank_lower :
    LowerSemicontinuousAt (fun z => hyperRank f φ z n) y := by
  intro v e
  filter_upwards [hyper_rank_inequality p l q c φ a₁ a₂ n,h₁,h₂] with z u k b
  dsimp at e ⊢
  omega

theorem hyper_iso_near (e : IsIso ((fibreFunctor f y n).map φ)) :
    ∀ᶠ z in 𝓝 y, IsIso ((fibreFunctor f z n).map φ) := by
  filter_upwards [hyper_epi_near p l q c φ a₁ a₂ n h₁ inferInstance,
    hyper_mono_near p l q c φ a₁ a₂ n h₂ inferInstance] with z u v using isIso_of_mono_of_epi _
end Oka.Grauert.AnalyticSpace.Cohomology
