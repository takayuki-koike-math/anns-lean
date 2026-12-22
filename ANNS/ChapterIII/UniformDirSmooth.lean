module

public import ANNS.ChapterIII.UniformDirSurface

/-! # ANNS III.2.176. Smoothness of functions in ordinary complex coordinates. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X → ℝ} {h : ℝ → ℝ} {l : X → E}


def C (D : Surface A) (l : X → E) (x : X) : Prop :=
  ContDiffAt ℝ ∞ (l ∘ (D.c x).symm) (D.c x x)

theorem trans_analytic (hi : x ∈ (D.c i).source) (hj : x ∈ (D.c j).source) :
    AnalyticAt ℂ (D.c j ∘ (D.c i).symm) (D.c i x) :=
  (good_chart_iff hi).mp (TranslationCurve.chart_good hj)

theorem transport (hi : x ∈ (D.c i).source) (hj : x ∈ (D.c j).source)
    (hl : ContDiffAt ℝ ∞ (l ∘ (D.c j).symm) (D.c j x)) :
    ContDiffAt ℝ ∞ (l ∘ (D.c i).symm) (D.c i x) := by
  have ht := ((trans_analytic hi hj).contDiffAt (n:=∞)).restrict_scalars ℝ
  have hm : (D.c j ∘ (D.c i).symm) (D.c i x) = D.c j x := by simp [(D.c i).left_inv hi]
  apply ((show ContDiffAt ℝ ∞ (l ∘ (D.c j).symm)
      ((D.c j ∘ (D.c i).symm) (D.c i x)) by rw [hm]; exact hl).comp _ ht).congr_of_eventuallyEq
  filter_upwards [((D.c i).tendsto_symm hi).eventually ((D.c j).eventually_left_inverse hj)] with z hz
  exact congrArg l hz.symm

theorem smooth_iff (hi : x ∈ (D.c i).source) :
    D.C l x ↔ ContDiffAt ℝ ∞ (l ∘ (D.c i).symm) (D.c i x) :=
  ⟨transport hi (D.center x),transport (D.center x) hi⟩

theorem C.read (hl : D.C l x) (hi : x ∈ (D.c i).source) :
    ContDiffAt ℝ ∞ (l ∘ (D.c i).symm) (D.c i x) := (smooth_iff hi).mp hl

theorem C.cont (hl : D.C l x) : ContinuousAt l x := by
  have hx := D.center x
  have ht := hl.read hx
  apply (ht.continuousAt.comp (D.c x |>.continuousAt hx)).congr_of_eventuallyEq
  exact ((D.c x).eventually_left_inverse hx).mono fun _ h => congrArg l h.symm

theorem C.congr {v : X → E} (hl : D.C l x) (he : l =ᶠ[𝓝 x] v) : D.C v x :=
  (hl.read (D.center x)).congr_of_eventuallyEq
    (he.symm.comp_tendsto ((D.c x).tendsto_symm (D.center x)))

theorem analytic (D : Surface A) (h : A.Good F x) : D.C F x :=
  (((good_chart_iff (D.center x)).mp h).contDiffAt (n:=∞)).restrict_scalars ℝ

theorem C.const (D : Surface A) (a : E) : D.C (fun _ => a) x := contDiffAt_const

end Surface

end ANNS.ChapterIII.Uniformization
