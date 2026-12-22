module

public import ANNS.ChapterIII.TangentMetricRealPart

/-! # ANNS v1.2 p.517, III.2.178. Coordinates of the real field and of the metric on a centered disk -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

open ComplexTangent TopologicalSpace Atlas HolBundle HolBundle.Presentation KodairaEmbedding
open CurveLocalOrder
open scoped ContDiff ComplexConjugate ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (η : Global (Tangent.cotangent b)) (g : (Tangent.bundle b).data.Metric)
    {i x : X}



open Tangent.Hermitian

theorem gram_smooth {z : H 1} (hz : z ∈ (b.coord i).target) :
    ContDiffAt ℝ ∞ (gramAt b g i ∘ (b.coord i).symm) z := by
  have hs := (g.smooth (windowDisplay b i) 0 0).contDiffAt
    ((windowDisplay b i).domain.isOpen.mem_nhds (Tangent.Hermitian.domain (h:=b) i hz))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(b.coord i).open_target.eventually_mem hz] with y hy
  have he := Tangent.Hermitian.basis (h:=b) i ((b.coord i).map_target hy) 0
  exact (congrArg₂ (fun u v ↦ g.form ((b.coord i).symm y) u v) he he).symm

def weight (i x : X) : ℂ → ℂ := gramAt b g i ∘ coordPath b i x

theorem weight_ne (hi : x ∈ (b.coord i).source) : weight b g i x 0 ≠ 0 := by
  rw [weight,Function.comp_apply,coordPath_zero b hi]
  exact gram_ne b g hi

theorem weight_smooth (hi : x ∈ (b.coord i).source) :
    ∀ᶠ t in 𝓝 (0:ℂ), ContDiffAt ℝ ∞ (weight b g i x) t := by
  filter_upwards [coordPath_near b hi,(scalarLine_analytic (b.coord i x)).eventually_analyticAt]
    with t ht ha
  exact (gram_smooth b g (i:=i) ht).comp t (ha.contDiffAt.restrict_scalars ℝ)

def vectorCoord (i x : X) : ℂ → ℂ :=
  fun t ↦ component b i (coordPath b i x t) (V b η g (coordPath b i x t))

theorem vectorCoord_eq (hi : x ∈ (b.coord i).source) :
    ∀ᶠ t in 𝓝 (0:ℂ), vectorCoord b η g i x t =
      (1/2:ℂ) * conj ((localForm b η i ∘ coordPath b i x) t / weight b g i x t) := by
  filter_upwards [coordPath_chart b hi] with t ht
  exact (V_component b η g i _).trans (congrArg ((1/2:ℂ) * ·) (W_component b η g ht.1))

open scoped Manifold
/-- The complex number used for the real vector in the chosen tangent chart
comes from applying the derivative of the chart to the field. -/
theorem component_chart (hi : x ∈ (b.coord i).source) :
    letI := b.charted
    component b i x (V b η g x) =
      tangentSpaceCastModel 𝓘(ℂ,H 1) (b.coord i x)
        (mfderiv 𝓘(ℂ,H 1) 𝓘(ℂ,H 1) (b.coord i) x (V b η g x)) 0 := by
  let := b.charted
  exact congrFun (Tangent.chart_derivative b i ⟨x,hi⟩ (V b η g x)) 0

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
