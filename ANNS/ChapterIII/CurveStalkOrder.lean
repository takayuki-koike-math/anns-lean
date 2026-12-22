module

public import ANNS.ChapterIII.CurvePointParameter

/-! # ANNS v1.2 p.517, III.2.178. Stalk order equals analytic order in a centered curve chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

open ComplexTangent VanishingOrder


open TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open Atlas AnalyticGeometry LocalCoordinates
open QuotientCoherence (germAt)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    {i x : X} {U : Opens X}

def coordPath (i x : X) : ℂ → X := (b.coord i).symm ∘ scalarLine (b.coord i x)

theorem coordPath_zero (hi : x ∈ (b.coord i).source) : coordPath b i x 0 = x := by
  rw [coordPath,Function.comp_apply,scalarLine_zero,(b.coord i).left_inv hi]

theorem coordPath_near (hi : x ∈ (b.coord i).source) :
    ∀ᶠ z in 𝓝 (0:ℂ), scalarLine (b.coord i x) z ∈ (b.coord i).target :=
  (scalarLine_analytic _).continuousAt.eventually ((b.coord i).open_target.eventually_mem
    (by rw [scalarLine_zero]; exact (b.coord i).map_source hi))

theorem coordPath_chart (hi : x ∈ (b.coord i).source) :
    ∀ᶠ z in 𝓝 (0:ℂ), coordPath b i x z ∈ (b.coord i).source ∧
      b.coord i (coordPath b i x z) 0 = z + b.coord i x 0 := by
  filter_upwards [coordPath_near b hi] with z hz
  refine ⟨(b.coord i).map_target hz,?_⟩
  rw [coordPath,Function.comp_apply,(b.coord i).right_inv hz]
  simp [scalarLine,ray,axis]

theorem coordPath_analytic (hi : x ∈ (b.coord i).source) {f : X → ℂ}
    (hf : A.Good f x) : AnalyticAt ℂ (f ∘ coordPath b i x) 0 := by
  have h : AnalyticAt ℂ (f ∘ (b.coord i).symm) (scalarLine (b.coord i x) 0) := by
    rw [scalarLine_zero]
    exact (good_iff (b.admitted i) hi).mp hf
  exact h.comp (scalarLine_analytic _)

theorem stalk_order (hi : x ∈ (b.coord i).source) (hx : x ∈ U) (s : A.Ring U)
    (f : X → ℂ) (he : ∀ p : U, s.val p = f p.val) :
    pointOrder (germAt A.object hx s) = analyticOrderAt (f ∘ coordPath b i x) 0 := by
  obtain ⟨z,rfl⟩ : ∃ z : rangeChart b i, (chartParam b i).val.base z = x :=
    ⟨⟨b.coord i x,(b.coord i).map_source hi⟩,(b.coord i).left_inv hi⟩
  have hz : b.coord i ((chartParam b i).val.base z) = z.val :=
    (b.coord i).right_inv z.property
  rw [coordPath,hz]
  exact parameter_order b z hx s f he

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
