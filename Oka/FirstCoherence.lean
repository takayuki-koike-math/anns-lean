module

public import Oka.KernelGeneration

@[expose] public section
/-! Oka's first coherence theorem for the actual structure sheaf on every open set of a finite-dimensional complex normed space. -/
section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false

def unitGeneratingSections {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) : (SheafOfModules.unit R).GeneratingSections where
  I := PUnit
  s _ := (SheafOfModules.unitHomEquiv _).toFun (𝟙 _)
  epi := by
    let s : PUnit → (SheafOfModules.unit R).sections :=
      fun _ => (SheafOfModules.unitHomEquiv _).toFun (𝟙 _)
    have he : SheafOfModules.ιFree (R := R) PUnit.unit ≫
        (SheafOfModules.unit R).freeHomEquiv.symm s = 𝟙 (SheafOfModules.unit R) := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      simp [s]
    exact epi_of_epi_fac he

instance unitGeneratingSections_finite {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) : (unitGeneratingSections R).IsFiniteType where
  finite := inferInstanceAs (Finite PUnit)

theorem unit_isFiniteType {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) : (SheafOfModules.unit R).IsFiniteType := by
  let G := unitGeneratingSections R
  refine ⟨⟨G.localGeneratorsData, ?_⟩⟩
  refine { isFiniteType := ?_ }
  intro U
  change (G.map _ _).IsFiniteType
  infer_instance

end
end Oka.SiteSections

namespace Oka.AnalyticSheaf
open scoped Manifold ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
set_option backward.isDefEq.respectTransparency false

/-- Structure sheaf coherence on any finite-dimensional complex manifold. -/
theorem manifold_structureSheaf_coherent {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] (D : Opens X) :
    Coherent (structureSheaf (E := E) D)
      (SheafOfModules.unit (structureSheaf (E := E) D)) := by
  refine ⟨SiteSections.unit_isFiniteType _, ?_⟩
  intro U n φ
  exact SiteSections.kernel_isFiniteType D U φ

/-- Oka I, with no external geometric or analytic theorem input. -/
theorem structureSheaf_coherent (D : Opens E) :
    Coherent (structureSheaf (E := E) D)
      (SheafOfModules.unit (structureSheaf (E := E) D)) := by
  refine ⟨SiteSections.unit_isFiniteType _, ?_⟩
  intro U n φ
  exact SiteSections.kernel_isFiniteType D U φ

/-- The first coherence theorem on an arbitrary open subset of ℂⁿ, including n = 0. -/
theorem oka_first (n : ℕ) (D : Opens (Fin n → ℂ)) :
    Coherent (structureSheaf (E := Fin n → ℂ) D)
      (SheafOfModules.unit (structureSheaf (E := Fin n → ℂ) D)) :=
  structureSheaf_coherent D

end
end Oka.AnalyticSheaf
end
