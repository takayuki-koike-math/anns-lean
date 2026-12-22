module

public import ANNS.ChapterIII.UniformDirPrimitive

/-! # ANNS III.2.176. A cutoff simple pole with compact support. -/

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

structure Source (D : Surface A) (p : X) (H : X → ℂ) : Prop where
  compact : HasCompactSupport H
  smooth : ∀ x,x ≠ p → D.C H x
  near : ∀ᶠ x in 𝓝 p,H x = (D.c p x - D.c p p)⁻¹

namespace Source

variable {H : X → ℂ} (L : D.Source p H)


theorem exists_source [T2Space X] (D : Surface A) (p : X) : ∃ H, D.Source p H := by
  let e := D.c p
  have hp := D.center p
  obtain ⟨u,h⟩ := D.cut_point (e.open_source.mem_nhds hp)
  let f : ℂ → ℂ := fun z => (z - e p)⁻¹
  refine ⟨u • (f ∘ e),h.compact.smul_right,fun x hx => ?_,?_⟩
  · by_cases he : x ∈ e.source
    · have hn : e x - e p ≠ 0 := sub_ne_zero.mpr (fun l => hx (e.injOn he hp l))
      have ha : AnalyticAt ℂ f (D.c p x) := (analyticAt_id.sub analyticAt_const).inv hn
      exact (h.smooth x).smul (C.pull he (ha.contDiffAt.restrict_scalars ℝ))
    apply C.zero_of_out
    exact fun hm => he (h.inside ((closure_mono
      (show support (u • (f ∘ e)) ⊆ support u from
        fun _ hu he => hu (by simp [he]))) hm))
  · filter_upwards [h.one p rfl] with y hy
    change u y • f (e y) = _
    rw [hy,Pi.one_apply,one_smul]

include L in
theorem near_good : ∀ᶠ x in 𝓝 p,x ≠ p → A.Good H x := by
  let e := D.c p
  filter_upwards [eventually_eventually_nhds.mpr L.near,e.open_source.mem_nhds (D.center p)]
    with y hy h hn
  have ht : AnalyticAt ℂ (fun z : ℂ => (z - e p)⁻¹) (e y) :=
    (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr fun he => hn (e.injOn h (D.center p) he))
  exact ((line_good.mpr ht).comp (line_iff.mpr (TranslationCurve.chart_good h))).congr
    (by exact EventuallyEq.symm hy)

end Source

end Surface

end ANNS.ChapterIII.Uniformization
