module

public import Oka.HyperMiddleFinite
public import Oka.HyperSpectralPropagation
public import Oka.CohomologyDoubleEuler

/-! Finite dimensions after applying an exact functor to complex vector spaces. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] [F.PreservesHomology]
variable {A B : D}

abbrev FiniteAt (X : D) := FiniteDimensional ℂ ↥(F.obj X)

def size (X : D) : ℕ := Module.finrank ℂ ↥(F.obj X)

omit [Abelian D] [F.PreservesZeroMorphisms] [F.PreservesHomology] in
theorem size_iso (e : A ≅ B) : size F A = size F B :=
  (F.mapIso e).toLinearEquiv.finrank_eq

omit [F.PreservesHomology] in
theorem size_zero (h : IsZero A) : size F A = 0 := by
  let _ := ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero h)
  exact Module.finrank_zero_of_subsingleton

theorem finite_of_mono (f : A ⟶ B) [Mono f] (b : FiniteAt F B) : FiniteAt F A :=
  Module.Finite.of_injective (F.map f).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

theorem finite_of_epi (f : A ⟶ B) [Epi f] (a : FiniteAt F A) : FiniteAt F B :=
  Module.Finite.of_surjective (F.map f).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)

theorem stable : Stable (FiniteAt F) where
  zero h := finite_test.zero (F.map_isZero h)
  of_iso e := finite_test.of_iso (F.mapIso e)
  kernel f a _ := finite_of_mono F (kernel.ι f) a
  cokernel f _ b := finite_of_epi F (cokernel.π f) b
  extension T h := finite_middle (T.map F) (h.exact.map F)
end Oka.Grauert.Hyper.Numeric
