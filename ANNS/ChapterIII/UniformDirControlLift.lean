module

public import ANNS.ChapterIII.UniformDirControlEnergy

/-! # ANNS III.2.176. Extension in a single scalar chart for the local mean estimate. -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
open Planar.Poincare


namespace FiniteEnergy


theorem lift [T2Space X] (hu : D.FiniteEnergy u)
    (hk : IsCompact U) (hi : U ⊆ (D.c i).target) :
    ∃ v : ℂ → ℝ,ContDiff ℝ ∞ v ∧ ∀ z ∈ U,v =ᶠ[𝓝 z] u ∘ (D.c i).symm := by
  let e := D.c i
  have he := (e.symm.mapsTo.mono_left hi).image_subset
  obtain ⟨η,hη⟩ := D.cutoff (hk.image_of_continuousOn (e.continuousOn_symm.mono hi)) he e.open_source
  have htest := hη.toTest.mul_near (fun x _ => hu.smooth x)
  have hs := (support_mul η u).trans (inter_subset_left.trans hη.inside)
  refine ⟨_,htest.move_smooth hs,fun z hz => ?_⟩
  have ha := hη.one _ (mem_image_of_mem e.symm hz)
  refine (move_eq (e:=e) (u:=η*u) (hi hz)).trans ?_
  filter_upwards [(e.symm.continuousAt (hi hz)).eventually ha] with y hy
  simp [hy]
  rfl

theorem pull_energy (hu : D.FiniteEnergy u)
    (hk : IsCompact U) (hi : U ⊆ (D.c i).target) {v : ℂ → ℝ}
    (he : ∀ z ∈ U,v =ᶠ[𝓝 z] u ∘ (D.c i).symm) :
    (∫ z in U, energy v z) ≤ D.total u := by
  refine le_of_eq_of_le (setIntegral_congr_fun hk.measurableSet ?_) (hu.integral hk.measurableSet hi)
  intro z hz
  exact congrArg (fun a : ℂ => ‖a‖ ^ 2) (Planar.grad_congr (he z hz))

theorem cont (hu : D.FiniteEnergy u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun _ => (hu.smooth _).cont

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem density_bound (hk : IsCompact U) (hi : U ⊆ (D.c i).target) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U,D.ρ i z ≤ M := by
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn ((D.smooth i).continuousOn.mono hi)
  exact ⟨max 0 M,le_max_left _ _,fun z hz => le_trans (le_abs_self _) ((hm z hz).trans
    (le_max_right _ _))⟩

end FiniteEnergy

end Surface

end ANNS.ChapterIII.Uniformization
