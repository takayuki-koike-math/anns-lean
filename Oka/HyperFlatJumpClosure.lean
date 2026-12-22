module

public import Oka.HyperSimultaneousJump

/-! For a family with no flatness hypothesis the analytic closures of the jump loci recover the original tests at every flat fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 98000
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

include p l in
theorem jump_closure (n : ℤ) (r : ℕ) :
    AnalyticSubset Y.A (closure {z | r ≤ fibreSize f K z n}) :=
  (level_degree p l n r).closure

include p l a in
theorem jump_closure_iff (n : ℤ) (r : ℕ) :
    y ∈ closure {z | r ≤ fibreSize f K z n} ↔ r ≤ fibreSize f K y n :=
  analytic_closure_at (J := fun z => fibreSize f K z n) (r ≤ ·)
    ((fibre_near_le p l a n).mono fun _ h u => u.trans h)

include p l in
theorem nonflat_of_missing_jump (n : ℤ) (r : ℕ)
    (h : y ∈ closure {z | r ≤ fibreSize f K z n}) (e : fibreSize f K y n < r) :
    ∃ i, ¬FlatAlong f.lift (K.obj.X i) y X.scalars := by
  by_contra! w
  exact e.not_ge ((jump_closure_iff p l w n r).mp h)

include t
theorem profile_closure (P : (ℤ → ℕ) → Prop) :
    AnalyticSubset Y.A (closure {z | P (fibreSize f K z)}) :=
  (fibre_test t P).closure

include a in
theorem profile_closure_iff (P : (ℤ → ℕ) → Prop) (h : ∀ u v, u ≤ v → P u → P v) :
    y ∈ closure {z | P (fibreSize f K z)} ↔ P (fibreSize f K y) :=
  analytic_closure_at (J := fibreSize f K) P ((fibre_near_all t a).mono fun _ e => h _ _ e)
end Oka.Grauert.AnalyticSpace.Cohomology
