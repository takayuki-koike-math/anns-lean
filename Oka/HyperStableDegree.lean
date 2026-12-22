module

public import Oka.HyperBoundedChange

/-! A degree in which a direct image is locally free and commutes with all further changes of base. The property is tested on a finite prefix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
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

structure StableDegree (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) : Prop where
  free : FiniteLocallyFree (Y := Y) (originalGroup f K n)
  comparison : ∀ {W Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}
    (s : IsPullback j g f k), IsIso (hyperChange s K n)

theorem StableDegree.of_iso (u : StableDegree f L n) (e : K ≅ L) :
    StableDegree f K n :=
  ⟨u.free.of_iso ((directCoh f.lift.σ n).mapIso e.symm),
    fun s => (change_iso s e n).mpr (u.comparison s)⟩

theorem StableDegree.of_prefix (u : StableDegree f (prefixTo K m) n) (h : n < m) :
    StableDegree f K n :=
  ⟨u.free.of_iso (prefixIso f K m n h).symm,
    fun s => (change_prefix s K n m h).mpr (u.comparison s)⟩

theorem StableDegree.of_changed_prefix
    (u : StableDegree g (changed j (prefixTo K m)) n) (h : n < m) :
    StableDegree g (changed j K) n :=
  (u.of_iso (mapWindow (pull j) K ((-m : ℤ) : EInt) ⊤).symm).of_prefix h

include t in
theorem ComplexOn.stable (h : ∀ z, ComplexOn f K k z) (s : IsPullback j g f k)
    (n : ℤ) : StableDegree g (changed j K) n :=
  ⟨(ComplexOn.on_base t h s).1 n,fun w => ((ComplexOn.on_base t h s).2.2 w).1 n⟩

def UniversalDegree (f : X ⟶ Y)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (k : Z ⟶ Y) (n : ℤ) :=
  ∀ {T D : AnalyticSpace} {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z},
    IsPullback a b f (i ≫ k) → StableDegree b (changed a K) n

theorem UniversalDegree.here (u : UniversalDegree f K k n) (s : IsPullback j g f k) :
    StableDegree g (changed j K) n :=
  u (i := 𝟙 Z) (by rw [id_comp]; exact s)

theorem UniversalDegree.restrict (u : UniversalDegree f K k n) (i : D ⟶ Z) :
    UniversalDegree f K (i ≫ k) n := by
  intro A B a b l s
  exact u (i := l ≫ i) (by rwa [assoc])

include t in
theorem ComplexOn.universal (h : ∀ z, ComplexOn f K k z) (n : ℤ) :
    UniversalDegree f K k n :=
  fun {_ _ _ _ i} s => ComplexOn.stable t
    (ComplexOn.restrict t i (fun _ => h _)) s n

include p l in
theorem universal_below (h : ∀ z, ComplexOn f (prefixTo K m) k z) (v : n < m) :
    UniversalDegree f K k n :=
  fun w => (ComplexOn.universal (prefix_terms p l m) h n w).of_changed_prefix v
end Oka.Grauert.AnalyticSpace.Cohomology
