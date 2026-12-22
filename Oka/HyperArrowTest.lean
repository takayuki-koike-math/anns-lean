module

public import Oka.HyperArrowRanks
public import Oka.HyperDerivedFibre
public import Oka.ResidueRankLinear

/-! A zero cone group detects an epimorphism and a monomorphism in consecutive degrees. Vanishing of all cone groups detects the derived isomorphism on the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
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

include p l in
theorem hyper_mono_iff (y : Y) (n : ℤ) :
    Mono ((fibreFunctor f y n).map φ) ↔ hyperNullity f φ y n = 0 :=
  let _ : FiniteDimensional ℂ ↥((fibreFunctor f y n).obj K) := fibre_finite_each p l y n
  (ModuleCat.mono_iff_injective _).trans (injective_test _)

include q c in
theorem hyper_epi_iff (y : Y) (n : ℤ) :
    Epi ((fibreFunctor f y n).map φ) ↔ hyperCorank f φ y n = 0 :=
  let _ : FiniteDimensional ℂ ↥((fibreFunctor f y n).obj L) := fibre_finite_each q c y n
  (ModuleCat.epi_iff_surjective _).trans
    (surjective_test ((fibreFunctor f y n).map φ).hom (hyper_corank_rank q c φ y n))

include p l q c

theorem cone_test (y : Y) (n : ℤ) :
    fibreSize f (arrowCone φ) y n = 0 ↔
      Epi ((fibreFunctor f y n).map φ) ∧ Mono ((fibreFunctor f y (n+1)).map φ) := by
  rw [cone_size p l q c, Nat.add_eq_zero_iff, hyper_epi_iff q c, hyper_mono_iff p l]

theorem derived_cone_test (y : Y) :
    IsIso ((derivedFibre f y).map φ) ↔ ∀ n, fibreSize f (arrowCone φ) y n = 0 := by
  rw [derivedFibre_iso]
  simp_rw [cone_test p l q c]
  constructor
  · intro h n
    have := h n
    have := h (n+1)
    exact ⟨inferInstance,inferInstance⟩
  · intro h n
    have := (h n).1
    have w := (h (n-1)).2
    rw [sub_add_cancel] at w
    exact isIso_of_mono_of_epi _
end Oka.Grauert.AnalyticSpace.Cohomology
