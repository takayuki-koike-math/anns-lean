module

public import ANNS.ChapterIII.UniformDirGlobal

/-! # ANNS III.2.176. Replacing the corrected principal part by an actual pole chart. -/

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

namespace Source

variable {H : X → ℂ} (L : D.Source p H)


def reciprocal (a : ℂ) (k : ℂ → ℂ) (z : ℂ) : ℂ := (z - a) / (1 + (z - a) * k z)

theorem reciprocal_deriv (h : AnalyticAt ℂ f a) :
    HasStrictDerivAt (reciprocal a f) 1 a := by
  have hc := (hasStrictDerivAt_id a).sub_const a
  have hd : AnalyticAt ℂ (fun z => 1 + (z-a)*f z) a :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul h)
  have e := HasStrictDerivAt.div hc hd.hasStrictDerivAt (by simp)
  convert e using 1
  · funext z; rfl
  · simp

theorem reciprocal_analytic (h : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (reciprocal a f) a := by
  have hh := (analyticAt_id (𝕜:=ℂ) (z:=a)).sub (analyticAt_const (v:=a))
  exact hh.div (analyticAt_const.add (hh.mul h)) (by simp)

theorem reciprocal_inv (hn : z ≠ a) :
    (reciprocal a f z)⁻¹ = (z-a)⁻¹ + f z := by
  rw [reciprocal,inv_div,add_div,one_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

include L in
theorem chart_of_patch {k : X → ℂ} (hg : A.Good k p) (hh : ∀ x,x ≠ p → A.Good (H+k) x) :
    Nonempty (Pole A p (H+k)) := by
  let e := D.c p
  have hp := D.center p
  have he := (good_chart_iff hp).mp hg
  let f := reciprocal (e p) (k ∘ e.symm)
  have hd := (reciprocal_deriv he).hasStrictFDerivAt_equiv one_ne_zero
  let t := e.trans (hd.toOpenPartialHomeomorph f)
  have hm : p ∈ t.source := ⟨hp,hd.mem_toOpenPartialHomeomorph_source⟩
  have ha : A.Good t p :=
    (line_good.mpr (reciprocal_analytic he)).comp (line_iff.mpr (TranslationCurve.chart_good hp))
  obtain ⟨S,hS,ho,hs⟩ := _root_.mem_nhds_iff.mp (L.near.and ha.near)
  refine ⟨⟨hh,t.restrOpen S ho,⟨hm,hs⟩,?_,fun x h => (hS h.2).2,?_⟩⟩
  · change reciprocal (e p) _ (e p) = 0
    simp [reciprocal]
  intro x hx hxp
  have hc : x ∈ e.source := hx.1.1
  have hn : e x ≠ e p := fun h => hxp (e.injOn hc hp h)
  change H x + k x = (reciprocal (e p) (k ∘ e.symm) (e x))⁻¹
  rw [reciprocal_inv hn,comp_apply,e.left_inv hc,(hS hx.2).1]

end Source

end Surface

end ANNS.ChapterIII.Uniformization
