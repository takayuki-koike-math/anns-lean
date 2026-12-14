module

public import ANNS.ChapterI.FormCoordinateAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The almost-everywhere quotient of genuine locally L1 forms

The null space is defined using form coefficients, independently of currents.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Bundle MeasureTheory
open scoped Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ExteriorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) (ι : Type*) [Fintype ι]
    [MeasurableSpace E] (μ : Measure E)

local instance instFormClassesLocal1 : AddCommGroup (C.integrableForms ι μ) := inferInstance

def aeZeroForms : Submodule ℂ (C.integrableForms ι μ) where
  carrier := {α | ∀ j,C.formCoordinate α.val j =ᵐ[μ.restrict (C.chart j).target] 0}
  zero_mem' := by
    intro j
    exact Filter.Eventually.of_forall (fun y ↦ C.formCoordinate_zero ι j y)
  add_mem' := by
    intro α β hα hβ j
    filter_upwards [hα j,hβ j] with y hay hby
    change C.formCoordinate (α.val+β.val) j y=0
    rw [C.formCoordinate_add,hay,hby]
    exact zero_add _
  smul_mem' := by
    intro z α hα j
    filter_upwards [hα j] with y hay
    change C.formCoordinate (z • α.val) j y=0
    rw [C.formCoordinate_smul,hay]
    exact smul_zero z

abbrev FormClasses := C.integrableForms ι μ ⧸ C.aeZeroForms ι μ

def formClassMk : C.integrableForms ι μ →ₗ[ℂ] C.FormClasses ι μ := (C.aeZeroForms ι μ).mkQ

theorem formClassMk_eq_iff (α β : C.integrableForms ι μ) :
    C.formClassMk ι μ α=C.formClassMk ι μ β ↔
      ∀ j,C.formCoordinate α.val j =ᵐ[μ.restrict (C.chart j).target] C.formCoordinate β.val j := by
  change Submodule.Quotient.mk α=Submodule.Quotient.mk β ↔ _
  rw [Submodule.Quotient.eq]
  change (∀ j,((C.formCoordinatesLinear ι) (α.val-β.val)) j =ᵐ[μ.restrict (C.chart j).target] 0) ↔ _
  rw [map_sub]
  constructor
  · intro h j
    filter_upwards [h j] with y hy
    exact sub_eq_zero.mp hy
  · intro h j
    filter_upwards [h j] with y hy
    exact sub_eq_zero.mpr hy

end ANNS.SmoothBundle.CoordinateCover
