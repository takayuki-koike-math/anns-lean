module

public import Oka.GenericCohomologyProjected
public import Oka.ConstructibleProduct
public import Oka.ComponentsUnion
public import Oka.GenericCohomologyConstructible

/-! A common nowhere dense analytic exception for all terms of a family with locally finite projected supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange AnalyticFiltration Constructible FibreDimension
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt
variable {ι α : Type} {H : Y → α} {L : ι → SheafOfModules.{0} X.R}

theorem meagre_union {R : ι → Set Y} (u : LocallyFinite R) (h : ∀ t, IsMeagre (R t)) :
    IsMeagre (⋃ t, R t) := by
  let A := {t // (R t).Nonempty}
  have b : LocallyFinite (fun t : A => R t.val) := u.comp_injective Subtype.val_injective
  have : Countable A := Set.countable_univ_iff.mp (b.countable_univ fun t => t.property)
  refine (isMeagre_iUnion (f := fun t : A => R t.val) (fun t => h t.val)).mono ?_
  intro y e
  obtain ⟨t,k⟩ := mem_iUnion.mp e
  exact mem_iUnion.mpr ⟨⟨t,y,k⟩,k⟩

variable (h : ∀ j, ProperSupport f.base (L j)) (m : ∀ j, Coherent X.R (L j))
variable (u : LocallyFinite (fun j => projected f (L j)))
include h m u

theorem simultaneous (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    AnalyticSubset Y.A (⋃ j, exceptional f (L j)) ∧
      Dense (⋃ j, exceptional f (L j))ᶜ := by
  have t := u.subset (g := fun j => exceptional f (L j))
    (fun j => exceptional_subset (h j) (m j))
  exact ⟨Components.analytic_union _ t (fun j => analytic (h j) (m j)),
    dense_of_mem_residual (meagre_union t fun j => meagre (h j) (m j) b)⟩

theorem general_locally_finite : General Y (fun _ i z => ∀ j, OnBase f (L j) i z) := by
  intro Z i _ r
  let s := FibreProduct.canonical f i
  obtain ⟨a,d⟩ := simultaneous (fun j => proper_module s (h j))
    (fun j => coherent_pull _ (m j)) (locally_finite_pull s m u) r
  exact ⟨_,a,d,fun _ t j e => t (mem_iUnion.mpr ⟨j,e⟩)⟩

theorem family_stratified : Stratified Y (fun y j => numbers f (L j) y) := by
  refine Stratified.locally_finite (J := fun j => numbers f (L j))
    (fun j => stratified (h j) (m j)) u ?_
  intro j x y a b
  exact funext fun q => (zero_off (h j) (m j) a q).trans (zero_off (h j) (m j) b q).symm
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
