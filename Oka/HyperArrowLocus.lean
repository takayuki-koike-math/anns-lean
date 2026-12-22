module

public import Oka.HyperArrowPersistence

/-! Analytic determinantal loci on an analytic subset. Flatness is imposed only along its fibres and constancy of dimensions only within that subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 129000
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
variable {E : Set Y} (e : AnalyticSubset Y.A E)
variable (d₁ : ∀ y ∈ E, ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (d₂ : ∀ y ∈ E, ∀ i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (n : ℤ)
variable (e₁ : ∀ y ∈ E, ∀ᶠ z in 𝓝[E] y, fibreSize f K z n = fibreSize f K y n)
variable (e₂ : ∀ y ∈ E, ∀ᶠ z in 𝓝[E] y, fibreSize f L z n = fibreSize f L y n)

include e

theorem analytic_within {S : Set Y} (s : OnCompacts Y S)
    (h : ∀ y ∈ E, ∀ᶠ z in 𝓝[E] y, z ∈ S → y ∈ S) :
    AnalyticSubset Y.A (E ∩ S) := by
  apply ((Constructible.analytic e).inter s).closed
  apply isClosed_of_closure_subset
  intro y a
  have t : y ∈ E := e.closed.closure_subset (closure_mono inter_subset_left a)
  obtain ⟨z,⟨k,v⟩,m⟩ := ((mem_closure_iff_frequently.mp a).and_eventually
    (eventually_nhdsWithin_iff.mp (h y t))).exists
  exact ⟨t,m k v⟩

include p l q c d₁ d₂

include e₁ in
theorem corank_jump_within (r : ℕ) :
    AnalyticSubset Y.A (E ∩ {z | r ≤ hyperCorank f φ z n}) := by
  apply analytic_within e ((hyper_corank_degree p l q c φ n).test (r ≤ ·))
  intro y k
  filter_upwards [e₁ y k,eventually_nhdsWithin_of_eventually_nhds
    (corank_bound_near p l q c φ (d₁ y k) (d₂ y k) n)] with z h v
  omega

include e₂ in
theorem nullity_jump_within (r : ℕ) :
    AnalyticSubset Y.A (E ∩ {z | r ≤ hyperNullity f φ z n}) := by
  have s := hyper_nullity_below p l q c φ (n+1)
  apply analytic_within e (s.test (fun d => r ≤ d ⟨n,by simp⟩))
  intro y k
  filter_upwards [e₂ y k,eventually_nhdsWithin_of_eventually_nhds
    (nullity_bound_near p l q c φ (d₁ y k) (d₂ y k) n)] with z h v
  omega

include e₁ e₂

theorem rank_drop_within (r : ℕ) :
    AnalyticSubset Y.A (E ∩ {z | hyperRank f φ z n ≤ r}) := by
  have s := hyper_rank_below p l q c φ (n+1)
  apply analytic_within e (s.test (fun d => d ⟨n,by simp⟩ ≤ r))
  intro y k
  filter_upwards [e₁ y k,e₂ y k,eventually_nhdsWithin_of_eventually_nhds
    (hyper_rank_inequality p l q c φ (d₁ y k) (d₂ y k) n)] with z h g v
  omega
end Oka.Grauert.AnalyticSpace.Cohomology
