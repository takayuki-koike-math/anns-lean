module

public import ANNS.ChapterI.SmoothBundleCover

/-! # Identification with mathlib's actual smooth sections, ANNS I.8.14

The inverse trivializations glue the compatible family. Its smoothness follows
in genuine manifold charts. Conversely every `ContMDiffSection` has the stated
smooth local coordinates. These constructions are inverse, without a sheaf or
gluing hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle ChartedSpace IsManifold
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)

/-- The glued dependent section is genuinely smooth as a map to the total space. -/
theorem glue_contMDiff (f : C.compatible) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,Fin r → ℂ)) ∞
      (fun x ↦ (⟨x,C.glue f x⟩ : TotalSpace (Fin r → ℂ) B)) := by
  intro x
  obtain ⟨j,hj⟩ := C.covers x
  apply ((C.trivialization j).contMDiffAt_section_iff (C.source_subset j hj)).mpr
  have hs : ContDiffOn ℝ ∞ (fun y i ↦ (f.val j i).val y) (C.chart j).target :=
    contDiffOn_pi.mpr (fun i ↦ (f.val j i).property.1)
  have hc := hs.contMDiffOn.comp
    (contMDiffOn_of_mem_maximalAtlas (C.chart_smooth j)) (C.chart j).mapsTo
  apply (hc.contMDiffAt ((C.chart j).open_source.mem_nhds hj)).congr_of_eventuallyEq
  filter_upwards [(C.chart j).open_source.mem_nhds hj] with z hz
  change (C.trivialization j ⟨z,C.glue f z⟩).2 = fun i ↦ (f.val j i).val (C.chart j z)
  have he := congrFun ((C.trivialization j).coe_linearMapAt_of_mem (R := ℂ)
    (C.source_subset j hz)) (C.glue f z)
  rw [← he,C.glue_eq f j hz]
  exact (C.trivialization j).linearMapAt_symmₗ (C.source_subset j hz) _

def glueSection (f : C.compatible) : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B :=
  ⟨C.glue f,C.glue_contMDiff f⟩

theorem section_coordinate_smooth (s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B) (j : C.Index) :
    ContDiffOn ℝ ∞ (fun y ↦ (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
      (s ((C.chart j).symm y))) (C.chart j).target := by
  have ht := ((C.trivialization j).contMDiffOn_section_baseSet_iff).mp s.contMDiff.contMDiffOn
  have hc := ht.comp (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j))
    (fun y hy ↦ C.source_subset j ((C.chart j).map_target hy))
  apply hc.contDiffOn.congr
  intro y hy
  exact congrFun ((C.trivialization j).coe_linearMapAt_of_mem (R := ℂ)
    (C.source_subset j ((C.chart j).map_target hy))) _

def coordinates (s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B) : C.Family := fun j i ↦
  ⟨(C.chart j).target.indicator (fun y ↦
      (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) (s ((C.chart j).symm y)) i),
    ((contDiffOn_pi.mp (C.section_coordinate_smooth s j)) i).congr
      (fun _ hy ↦ indicator_of_mem hy _),
    fun _ hy ↦ indicator_of_notMem hy _⟩

theorem coordinates_apply (s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B)
    (j : C.Index) (i : Fin r) {y : E} (hy : y ∈ (C.chart j).target) :
    (C.coordinates s j i).val y =
      (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) (s ((C.chart j).symm y)) i := by
  change (C.chart j).target.indicator (fun z ↦
    (C.trivialization j).linearMapAt ℂ ((C.chart j).symm z) (s ((C.chart j).symm z)) i) y = _
  exact indicator_of_mem hy _

theorem localValue_coordinates (s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B)
    (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source) :
    C.localValue (C.coordinates s) j x = s x := by
  dsimp only [localValue]
  have he : (fun i ↦ (C.coordinates s j i).val (C.chart j x)) =
      (C.trivialization j).linearMapAt ℂ x (s x) := by
    funext i
    rw [C.coordinates_apply s j i ((C.chart j).map_source hx)]
    exact congrArg (fun z : M ↦ (C.trivialization j).linearMapAt ℂ z (s z) i)
      ((C.chart j).left_inv hx)
  rw [he]
  exact (C.trivialization j).symmₗ_linearMapAt (C.source_subset j hx) _

def sectionFamily (s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B) : C.compatible :=
  ⟨C.coordinates s,by
    intro j k x
    rw [C.localValue_coordinates s j x.property.1,C.localValue_coordinates s k x.property.2]⟩

theorem glue_sectionFamily (s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B) :
    C.glueSection (C.sectionFamily s) = s := by
  apply ContMDiffSection.ext
  intro x
  exact C.localValue_coordinates s (C.covers x).choose (C.covers x).choose_spec

theorem sectionFamily_glue (f : C.compatible) : C.sectionFamily (C.glueSection f) = f := by
  apply C.glue_injective
  have h := C.glue_sectionFamily (C.glueSection f)
  exact congrArg (fun s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B ↦ (s : ∀ x,B x)) h

/-- Compatible families and ordinary global smooth sections are canonically equivalent. -/
def sectionEquiv : C.compatible ≃ ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B where
  toFun := C.glueSection
  invFun := C.sectionFamily
  left_inv := C.sectionFamily_glue
  right_inv := C.glue_sectionFamily

end ANNS.SmoothBundle.CoordinateCover
