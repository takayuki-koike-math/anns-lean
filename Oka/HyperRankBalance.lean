module

public import Oka.HyperMeasurements
public import Oka.ShortLinear

/-! Dimension of short exact sequences and homology after an exact complex-linear realization. -/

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
open Oka.Grauert.AnalyticSpace.Cohomology.Row.Block

theorem short_size (T : ShortComplex D) (h : T.ShortExact) (t : FiniteAt F T.X₂) :
    size F T.X₂ = size F T.X₁ + size F T.X₃ := by
  have := h.mono_f
  have := h.epi_g
  have b := h.map F
  have w : ShortLinear (F.map T.f).hom (F.map T.g).hom :=
    ⟨(ModuleCat.mono_iff_injective _).mp b.mono_f,
      LinearMap.exact_iff.mpr ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp b.exact).symm,
      (ModuleCat.epi_iff_surjective _).mp b.epi_g⟩
  exact w.dimension

def rank (g : A ⟶ B) : ℕ := dimImage (F.map g)

theorem homology_size (T : ShortComplex D) (t : FiniteAt F T.X₂) :
    size F T.homology + rank F T.f + rank F T.g = size F T.X₂ := by
  let _ : FiniteDimensional ℂ ↥(T.map F).X₂ := t
  have e := (T.mapHomologyIso F).toLinearEquiv.finrank_eq
  unfold size
  rw [← e]
  exact balance_linear (T.map F)

theorem homology_le (T : ShortComplex D) (t : FiniteAt F T.X₂) :
    size F T.homology ≤ size F T.X₂ := by
  have := homology_size F T t
  omega
end Oka.Grauert.Hyper.Numeric
