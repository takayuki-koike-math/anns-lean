module

public import ANNS.ChapterIII.UniformDirConstant

/-! # ANNS III.2.176. Differences of the local corrections are locally constant. -/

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


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {Y : D.Hilbert} {s t : X → ℂ}

theorem Patch.difference (hs : Patch D p H Y S s) (ht : Patch D p H Y T t)
    (hx : x ∈ S ∩ T) : A.Good (s-t) x := by
  by_cases h : x = p
  · subst x
    exact (hs.atPole hx.1).subtract (ht.atPole hx.2)
  have he := (hs.regular x hx.1 h).subtract (ht.regular x hx.2 h)
  rwa [add_sub_add_left_eq_sub] at he

theorem Patch.locally_constant (hs : Patch D p H Y S s) (ht : Patch D p H Y T t)
    (hS : IsOpen S) (hT : IsOpen T) (hx : x ∈ S ∩ T) :
    (s - t) =ᶠ[𝓝 x] fun _ => (s - t) x := by
  apply constant_ae (D:=D) (hS.inter hT) (fun _ h => hs.difference ht h) _ hx
  have h₁ := hs.agrees.filter_mono (ae_mono
    (Measure.restrict_mono (inter_subset_left (t:=T)) le_rfl))
  have h₂ := ht.agrees.filter_mono (ae_mono
    (Measure.restrict_mono (inter_subset_right (s:=S)) le_rfl))
  filter_upwards [h₁,h₂,ae_restrict_mem (hS.inter hT).measurableSet] with y h k hy
  change D.grad ((fun x => (s x).re) - fun x => (t x).re) y = 0
  rw [grad_sub (hs.smooth y hy.1).re (ht.smooth y hy.2).re,h,k,sub_self]

end Source

end Surface

end ANNS.ChapterIII.Uniformization
