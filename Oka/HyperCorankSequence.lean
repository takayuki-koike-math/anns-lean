module

public import Oka.HyperCorankDegree
public import Oka.HyperFibreDegrees

/-! Simultaneous constructibility of cokernel dimensions by bounding their support in the grading by that of the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 107000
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
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)
variable (r : ProperTerms f L.obj)

include t in
theorem stratified_minorant {ι : Type} {J : Y → ι → ℕ} (d : ι → ℤ) (e : Function.Injective d)
    (w : ∀ i, Stratified Y (fun y => J y i))
    (h : ∀ y i, J y i ≤ fibreSize f K y (d i)) : Stratified Y J := by
  apply Stratified.product (J := fun i y => J y i) w
  intro U u
  let S := ⋃ y ∈ U, fibreDegrees f K y
  refine ⟨d ⁻¹' S,(fibreDegrees_compact t u).preimage e.injOn,?_⟩
  intro i hi x hx y hy
  have a (z : Y) (b : z ∈ U) : J z i = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (h z i).trans_eq
    by_contra v
    exact hi (mem_iUnion₂.mpr ⟨z,b,by rw [fibreDegrees_eq t]; exact v⟩)
  exact (a x hx).trans (a y hy).symm

include p l

include r in
theorem hyper_corank_stratified :
    Stratified Y (hyperCorank f φ) := by
  refine stratified_minorant r id Function.injective_id
    (hyper_corank_degree p l r.proper r.coherent φ) ?_
  intro y n
  exact Nat.le.intro (hyper_corank_rank r.proper r.coherent φ y n)

include q c in
theorem hyper_corank_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => hyperCorank f φ y n.val) := by
  refine stratified_minorant (prefix_terms q c m) Subtype.val Subtype.val_injective
    (fun n => hyper_corank_degree p l q c φ n.val) ?_
  intro y n
  rw [← prefix_size f L y m n.val n.property]
  exact Nat.le.intro (hyper_corank_rank q c φ y n.val)
end Oka.Grauert.AnalyticSpace.Cohomology
