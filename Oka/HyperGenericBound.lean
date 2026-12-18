module

public import Oka.HyperSpecialNumbers
public import Oka.HyperBoundedChange

/-! On any reduced base, the size of the fibre hypercohomology is frequently bounded by the dimension of the central source of specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 100000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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

theorem dense_punctured {T : Type} [TopologicalSpace T] [T1Space T] {t : T}
    (q : (𝓝[≠] t).NeBot) {A : Set T} (u : Dense A) :
    ∃ᶠ w in 𝓝[≠] t, w ∈ A := by
  rw [frequently_nhdsWithin_iff,frequently_iff]
  intro U v
  obtain ⟨V,e,o,r⟩ := mem_nhds_iff.mp v
  have g : (V ∩ {t}ᶜ).Nonempty :=
    ((eventually_nhdsWithin_of_eventually_nhds (o.eventually_mem r)).and
      eventually_mem_nhdsWithin).exists
  obtain ⟨w,⟨p,d⟩,i⟩ := u.inter_open_nonempty _ (o.inter isClosed_singleton.isOpen_compl) g
  exact ⟨w,e p,i,d⟩

include p l

theorem near_special_source (y : Y) (n : ℤ) :
    ∀ᶠ z in 𝓝 y, specialSource f K z n ≤ specialSource f K y n := by
  have t := (special_size_level p l n (specialSource f K y n+1)).closed.isOpen_compl
  filter_upwards [t.mem_nhds (x := y) (Nat.not_succ_le_self _)] with z u
  exact Nat.le_of_not_gt u

theorem frequent_fibre_bound (b : ∀ y : Y, IsReduced (Y.LocalRing y))
    (q : (𝓝[≠] y).NeBot) (n : ℤ) :
    ∃ᶠ z in 𝓝[≠] y, fibreSize f K z n ≤ specialSource f K y n := by
  obtain ⟨E,_,d,e,_⟩ := generic_below p l b (n+1)
  refine ((dense_punctured q d).and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (near_special_source p l y n))).mono ?_
  rintro z ⟨w,h⟩
  exact (LocalRank.size_of_near Y.T Y.scalars _ z Y.atlas (RingHom.ext Y.reduce_constant)
    (e z w n (by omega))).symm.le.trans h
end Oka.Grauert.AnalyticSpace.Cohomology
