module

public import Oka.HyperSpecialSequence

/-! All five dimensions for the canonical specialization admit a common constructible partition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 137000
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
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

structure SpecialDimensions where
  source : ℕ
  target : ℕ
  rank : ℕ
  nullity : ℕ
  defect : ℕ

def specialProfile (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) : SpecialDimensions :=
  ⟨specialSource f K y n, fibreSize f K y n, specialRank f K y n,
    specialKernel f K y n, specialDefect f K y n⟩

include p l

theorem special_profiles_of {ι : Type} (d : ι → ℤ)
    (a : Stratified Y (fun y i => specialSource f K y (d i)))
    (b : Stratified Y (fun y i => fibreSize f K y (d i)))
    (c : Stratified Y (fun y i => specialDefect f K y (d i))) :
    Stratified Y (fun y i => specialProfile f K y (d i)) := by
  let g (A : (ι → ℕ) × (ι → ℕ) × (ι → ℕ)) (i : ι) : SpecialDimensions :=
    ⟨A.1 i, A.2.1 i, A.2.1 i - A.2.2 i, A.1 i - (A.2.1 i - A.2.2 i), A.2.2 i⟩
  have e : (fun y i => specialProfile f K y (d i)) =
      fun y => g ((fun i => specialSource f K y (d i)),
        (fun i => fibreSize f K y (d i)), (fun i => specialDefect f K y (d i))) := by
    funext y i
    have h := special_balance p l y (d i)
    have v := special_nullity p l y (d i)
    simp only [specialProfile,g]
    congr 1 <;> omega
  rw [e]
  exact (a.pair (b.pair c)).map g

theorem special_below (m : ℤ) :
    Stratified Y (fun y (n : Set.Iio m) => specialProfile f K y n.val) :=
  special_profiles_of p l Subtype.val (special_source_below p l m)
    (stratified_below p l m) (special_defect_below p l m)

theorem special_degree (n : ℤ) :
    Stratified Y (fun y => specialProfile f K y n) :=
  (special_below p l (n+1)).map (fun a => a ⟨n,show n < n+1 by omega⟩)

omit p l in
include t in
theorem special_profiles : Stratified Y (specialProfile f K) :=
  special_profiles_of t.proper t.coherent id (special_source_stratified t)
    (fibre_stratified t) (special_defect_stratified t)
end Oka.Grauert.AnalyticSpace.Cohomology
