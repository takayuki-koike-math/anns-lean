module

public import Oka.HyperStableDegree

/-! A single universal degree suffices to identify residues with the original fibre and to detect vanishing on all further pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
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
variable (s : IsPullback j g f k) (u : UniversalDegree f K k n)

def StableDegree.specialization (w : StableDegree f K n) (y : Y) :
    (residueFunctor y).obj (originalGroup f K n) ≅ fibreGroup f K y n :=
  let _ := w.comparison (FibreProduct.canonical f (pointIn y))
  let _ := hyperSpecialize_iso (K := K) (f := f) (y := y) n
  asIso (hyperSpecialize f y K n)

def UniversalDegree.residue (z : Z) :
    (residueFunctor z).obj (pushGroup j g K n) ≅ fibreGroup f K (k.base z) n :=
  (u.here s).specialization z ≪≫ (fibreTransport s z p l n).symm

include p l s u

theorem UniversalDegree.rank (z : Z) :
    fibreRank (pushGroup j g K n) z = fibreSize f K (k.base z) n :=
  (u.residue p l s z).toLinearEquiv.finrank_eq

theorem UniversalDegree.zero_iff :
    IsZero (pushGroup j g K n) ↔ ∀ z : Z, IsZero (fibreGroup f K (k.base z) n) := by
  refine ⟨fun e z => ((residueFunctor z).map_isZero e).of_iso (u.residue p l s z).symm,
    fun h => zero_of_residue (u.here s).free.coherent.1 ?_⟩
  exact fun z => (h z).of_iso (u.residue p l s z)

omit s in
theorem UniversalDegree.constant [PreconnectedSpace Z] (z w : Z) :
    fibreSize f K (k.base z) n = fibreSize f K (k.base w) n := by
  let e := FibreProduct.canonical f k
  rw [← u.rank p l e z,← u.rank p l e w]
  exact (u.here e).free.locally_constant.apply_eq_of_preconnectedSpace z w

omit s in
theorem UniversalDegree.one_fibre [PreconnectedSpace Z] [Nonempty D]
    (o : IsPullback a b f (i ≫ k)) (z : Z) :
    IsZero (pushGroup a b K n) ↔ IsZero (fibreGroup f K (k.base z) n) := by
  rw [UniversalDegree.zero_iff p l o (u.restrict i)]
  have e (x : D) : IsZero (fibreGroup f K ((i ≫ k).base x) n) ↔
      IsZero (fibreGroup f K (k.base z) n) := by
    rw [← fibre_size_zero p l,← fibre_size_zero p l]
    exact iff_of_eq (congrArg (· = 0) (u.constant p l (i.base x) z))
  obtain ⟨x⟩ := (inferInstance : Nonempty D)
  exact ⟨fun w => (e x).mp (w x),fun w x => (e x).mpr w⟩
end Oka.Grauert.AnalyticSpace.Cohomology
