module

public import ANNS.ChapterI.PairedExteriorLeibniz
public import ANNS.ChapterI.BundleFormIntegral
public import ANNS.ChapterI.ManifoldScalarCoordinates

/-! # The scalar exterior pairing of genuine bundle-valued tangent forms

Fiber and inverse-dual trivializations cancel. The resulting global scalar
form has exactly the already implemented shuffle product as its coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle Equiv
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ExteriorPairing ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) {p q : ℕ}
    (α : FormSection (E := E) (B := B) (Fin p))
    (β : DualFormSection (E := E) (B := B) (Fin q))

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def pairedSection : Section (E := E) (M := M) (p+q) :=
  fun x ↦ reindex finSumFinEquiv (wedge (α x) (β x))

theorem coordinate_pairedSection (j : C.Index) {y : E} (hy : y ∈ (C.chart j).target) :
    coordinate (C.chart j) (pairedSection α β) y=
      reindex finSumFinEquiv (wedge (C.formCoordinate α j y) (C.dualFormCoordinate β j y)) := by
  ext v
  simp only [coordinate,pairedSection,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    reindex_apply,wedge_apply]
  rw [C.pairedCoordinate_eq_intrinsic α β j hy,wedge_pullback]
  rfl

omit C [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
  [VectorBundle ℂ (Fin r → ℂ) B] in
theorem pairedSection_supported {K : Set M} (hβ : ∀ x ∉ K,β x=0) :
    ∀ x ∉ K,pairedSection α β x=0 := by
  intro x hx
  ext v
  change wedgeAlgebraic (α x) (β x) (v ∘ finSumFinEquiv)=0
  rw [hβ x hx,← coefficient_eq_wedge]
  exact (coefficient _ (α x)).map_zero

variable [FiniteDimensional ℝ E]

theorem pairedSection_coordinate_smooth
    (hα : ∀ j,ContDiffOn ℝ ∞ (C.formCoordinate α j) (C.chart j).target)
    (hβ : ∀ j,ContDiffOn ℝ ∞ (C.dualFormCoordinate β j) (C.chart j).target) (j : C.Index) :
    ContDiffOn ℝ ∞ (coordinate (C.chart j) (pairedSection α β)) (C.chart j).target := by
  have H := ((wedgeFinRealCLM (E := E) (F := Fin r → ℂ) (p := p) (q := q)).contDiff.comp_contDiffOn
    (hα j)).clm_apply (hβ j)
  exact H.congr (fun _ hy ↦ coordinate_pairedSection C α β j hy)

end ANNS.SmoothBundle.CoordinateCover
