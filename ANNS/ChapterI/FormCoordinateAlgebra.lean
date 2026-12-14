module

public import ANNS.ChapterI.BundleFormCoordinates
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Linear coordinates and locally integrable genuine form sections -/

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

def formCoordinatesLinear : FormSection (E := E) (B := B) ι →ₗ[ℂ]
    (C.Index → E → Form E (Fin r → ℂ) ι) where
  toFun := C.formCoordinate
  map_add' α β := by
    funext j y
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [formCoordinate_apply,Pi.add_apply,ContinuousAlternatingMap.add_apply,map_add]
  map_smul' z α := by
    funext j y
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [formCoordinate_apply,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,map_smul,
      RingHom.id_apply]

omit [Fintype ι] in
theorem formCoordinate_add (α β : FormSection (E := E) (B := B) ι) (j : C.Index) (y : E) :
    C.formCoordinate (α+β) j y=C.formCoordinate α j y+C.formCoordinate β j y :=
  congrFun (congrFun ((C.formCoordinatesLinear ι).map_add α β) j) y

omit [Fintype ι] in
theorem formCoordinate_smul (z : ℂ) (α : FormSection (E := E) (B := B) ι) (j : C.Index) (y : E) :
    C.formCoordinate (z • α) j y=z • C.formCoordinate α j y :=
  congrFun (congrFun ((C.formCoordinatesLinear ι).map_smul z α) j) y

omit [Fintype ι] in
theorem formCoordinate_zero (j : C.Index) (y : E) :
    C.formCoordinate (0 : FormSection (E := E) (B := B) ι) j y=0 :=
  congrFun (congrFun (map_zero (C.formCoordinatesLinear ι)) j) y

variable [MeasurableSpace E] (μ : Measure E)

local instance instFormCoordinateAlgebraLocal1 : NormedAddCommGroup (Form E (Fin r → ℂ) ι) := inferInstance
local instance instFormCoordinateAlgebraLocal2 : NormedSpace ℂ (Form E (Fin r → ℂ) ι) := inferInstance
local instance instFormCoordinateAlgebraLocal3 : NormedSpace ℝ (Form E (Fin r → ℂ) ι) := inferInstance

/-- Local L1 regularity of actual dependent forms in their actual bundle coordinates. -/
def integrableForms : Submodule ℂ (FormSection (E := E) (B := B) ι) :=
  (show Submodule ℂ (C.Index → E → Form E (Fin r → ℂ) ι) from {
    carrier := {a | ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ}
    zero_mem' := fun _ ↦
      (integrable_zero E (Form E (Fin r → ℂ) ι) μ).locallyIntegrable.locallyIntegrableOn _
    add_mem' := by
      intro a b ha hb j
      exact (ha j).add (hb j)
    smul_mem' := by
      intro z a ha j
      exact (ha j).smul z
  }).comap (C.formCoordinatesLinear ι)

end ANNS.SmoothBundle.CoordinateCover
