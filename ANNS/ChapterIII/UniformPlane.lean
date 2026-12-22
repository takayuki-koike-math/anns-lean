module

public import ANNS.ChapterIII.RiemannMapTheorem
public import ANNS.ChapterIII.CurveScalarChart
public import ANNS.ChapterIII.CurveDiskClassification

/-! # ANNS III.2.176. Univalent functions give regular plane coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

variable (b₁ : A.Pure 1)


theorem read_chart (h : A.Regular line F) :
    AnalyticOnNhd ℂ (F ∘ (chart b₁ i).symm) (chart b₁ i).target := by
  intro y hy
  have hh := (good_chart_iff ((chart b₁ i).map_target hy)).mp (line_iff.mp (h _))
  rwa [(chart b₁ i).right_inv hy] at hh

theorem read_inj (hi : Injective F) : InjOn (F ∘ (chart b₁ i).symm) (chart b₁ i).target :=
  hi.comp_injOn (chart b₁ i).symm.injOn

include b₁ in
theorem regular_map (h : A.Regular line F) (hi : Injective F) (x : X) :
    𝓝 (F x) ≤ Filter.map F (𝓝 x) := by
  have hx := TranslationCurve.center b₁ x
  let d := chart b₁ x
  have hh := open_map d.open_target (read_chart b₁ h) (read_inj b₁ hi) (d.map_source hx)
  rw [Function.comp_apply,d.left_inv hx,← Filter.map_map] at hh
  exact hh.trans (Filter.map_mono (d.tendsto_symm hx))

include b₁ in
theorem regular_embedding (h : A.Regular line F) (hi : Injective F) :
    Topology.IsOpenEmbedding F := by
  refine .of_continuous_injective_isOpenMap h.continuous hi fun S hS =>
    isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  exact regular_map b₁ h hi x (image_mem_map (hS.mem_nhds hx))

include b₁ in
theorem regular_inverse {j : ℂ → X} (h : A.Regular line F) (hi : Injective F)
    (hj : LeftInverse j F) (x : X) : line.RegularAt A j (F x) := by
  have hx := TranslationCurve.center b₁ x
  let d := chart b₁ x
  have hv : LeftInvOn (d ∘ j) (F ∘ d.symm) d.target := by
    intro y hy
    exact (congrArg d (hj (d.symm y))).trans (d.right_inv hy)
  have hh := analytic_inverse d.open_target (read_chart b₁ h) (read_inj b₁ hi) hv
    (d.map_source hx)
  rw [Function.comp_apply,d.left_inv hx] at hh
  apply (Atlas.regularAt_iff (b₁.admitted x) (show j (F x) ∈ (b₁.coord x).source from
    (hj x).symm ▸ b₁.mem x)).mpr
  have he : j ∘ F = id := funext hj
  refine ⟨(regular_embedding b₁ h hi).continuousAt_iff.mp (by rw [he]; exact continuousAt_id),?_⟩
  intro k
  rw [Subsingleton.elim k 0]
  exact line_good.mpr hh

end ANNS.ChapterIII.Uniformization
