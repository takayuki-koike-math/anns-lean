module

public import ANNS.ChapterIII.CanonicalSectionCoefficients

/-! # ANNS III.2.178. Scalar coordinates on an arbitrary Riemann surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


def chart (b : A.Pure 1) (i : X) : OpenPartialHomeomorph X ℂ :=
  (b.coord i).trans plane.toHomeomorph.toOpenPartialHomeomorph

theorem source (b : A.Pure 1) (i : X) : (chart b i).source = (b.coord i).source := by
  ext x
  exact and_iff_left (mem_univ _)

theorem center (b : A.Pure 1) (i : X) : i ∈ (chart b i).source :=
  (source b i).symm ▸ b.mem i

theorem good_chart_iff (hi : x ∈ (chart b i).source) :
    A.Good f x ↔ AnalyticAt ℂ (f ∘ (chart b i).symm) (chart b i x) := by
  rw [good_iff (b.admitted i) hi.1]
  change AnalyticAt ℂ (f ∘ (b.coord i).symm) (b.coord i x) ↔
    AnalyticAt ℂ ((f ∘ (b.coord i).symm) ∘ plane.symm) (plane (b.coord i x))
  constructor
  · intro h
    have t := h
    rw [← plane.symm_apply_apply (b.coord i x)] at t
    exact t.comp (plane.symm.analyticAt _)
  intro h
  have hs := h.comp (plane.analyticAt (b.coord i x))
  exact hs.congr (Eventually.of_forall fun z =>
    congrArg (f ∘ (b.coord i).symm) (plane.symm_apply_apply z))

theorem chart_good (hi : x ∈ (chart b i).source) : A.Good (chart b i) x := by
  apply (good_chart_iff hi).mpr
  apply analyticAt_id.congr
  exact ((chart b i).eventually_right_inverse
    ((chart b i).map_source hi)).mono fun _ h => h.symm

theorem coeff_analytic (hz : z ∈ (chart b i).target) :
    AnalyticAt ℂ (coeff e i ∘ (chart b i).symm) z := by
  have hx := (chart b i).map_target hz
  have he := (good_chart_iff hx).mp (coeff_good e i hx.1)
  rwa [(chart b i).right_inv hz] at he

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
