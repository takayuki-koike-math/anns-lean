module

public import ANNS.ChapterIII.UniformDirPartition
public import ANNS.ChapterIII.UniformDirChartIntegral

/-! # ANNS III.2.176. Stokes' formula for the Dirichlet pairing on a Riemann surface. -/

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

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

theorem wedge_add {w : X → ℝ} (hv : D.Test v) (hw : D.Test w) (u : X → ℝ) :
    D.wedge u (v+w) = D.wedge u v + D.wedge u w := by
  funext x
  simp only [Pi.add_apply,wedge,grad_add (hv.smooth x) (hw.smooth x),map_add,mul_add,Complex.add_im]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

/-- Stokes in the form needed for a potential singular outside the support of the test. -/
theorem stokes [T2Space X] (hv : D.Test v) (hu : ∀ x ∈ tsupport v,D.C u x) :
    Integrable (D.wedge u v) D.μ ∧ ∫ x,D.wedge u v x ∂D.μ = 0 := by
  let P : (X → ℝ) → Prop := fun w =>
    D.Test w ∧ Integrable (D.wedge u w) D.μ ∧ ∫ x,D.wedge u w x ∂D.μ = 0
  have hz : P 0 := by
    have he : D.wedge u 0 = 0 := by
      funext x
      exact D.wedge_out u (by simp)
    unfold P
    rw [he]
    exact ⟨Test.zero D,integrable_zero _ _ _,integral_zero _ _⟩
  have ha : ∀ w t,P w → P t → P (w+t) := by
    rintro w t ⟨hw,hi,hz⟩ ⟨ht,hj,hy⟩
    refine ⟨hw.add ht,?_⟩
    rw [wedge_add hw ht]
    refine ⟨hi.add hj,?_⟩
    rw [integral_add' hi hj,hz,hy,add_zero]
  have hl (i : X) (w : X → ℝ) (hw : D.Test w) (h : tsupport w ⊆ tsupport v)
      (hh : tsupport w ⊆ (D.c i).source) : P w :=
    ⟨hw,chart_curl hw (fun x hx => hu x (h hx)) hh⟩
  obtain ⟨w,hw,h⟩ := D.localize hv.compact (subset_univ _) isOpen_univ P hz ha hl
  have he : w*v = v := by
    funext x
    by_cases hx : x ∈ tsupport v
    · simp [(hw.one x hx).eq_of_nhds]
    · simp [nonzero_support hx]
  exact (show P v from he ▸ (h _ hv (Subset.refl _))).2

end Surface

end ANNS.ChapterIII.Uniformization
