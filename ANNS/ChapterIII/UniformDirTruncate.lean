module

public import ANNS.ChapterIII.UniformDirSource

/-! # ANNS III.2.176. Truncating the singularity without changing a prescribed closed set. -/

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

theorem Test.mul_near (hv : D.Test v) (hu : ∀ x ∈ tsupport v,D.C u x) : D.Test (v*u) := by
  refine ⟨fun x => ?_,hv.compact.mul_right⟩
  by_cases h : x ∈ tsupport v
  · exact (hv.smooth x).mul (hu x h)
  exact C.zero_of_out (fun hm => h (support_mul _ _ hm).1) D

theorem truncate [T2Space X] (hk : HasCompactSupport u)
    (hu : ∀ x,x ≠ p → D.C u x) (hs : IsClosed S) (he : p ∉ S) :
    ∃ w,D.Test w ∧ ∀ x ∈ S,w =ᶠ[𝓝 x] u := by
  obtain ⟨v,hv⟩ := D.cutoff (hk.isCompact.inter_right hs)
    (show tsupport u ∩ S ⊆ {p}ᶜ from fun _ h e => he ((show _ = p from e) ▸ h.2))
    isClosed_singleton.isOpen_compl
  refine ⟨v*u,hv.toTest.mul_near (fun x h => hu x (hv.inside h)),fun x hx => ?_⟩
  by_cases h : x ∈ tsupport u
  · filter_upwards [hv.one x ⟨h,hx⟩] with y hy
    simp [hy]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  simp [hy]

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_grad_off [T1Space X] (hu : ∀ x,x ≠ p → D.C u x) :
    Measurable (D.grad u) := by
  apply measurable_of_measurable_on_compl_singleton p
  have h := grad_on (measurableSet_singleton p).compl hu
  have eq : ({p}ᶜ : Set X).domRestrict (D.grad u) =
      ({p}ᶜ : Set X).domRestrict (({p}ᶜ : Set X).indicator (D.grad u)) :=
    funext fun y => (indicator_of_mem y.property _).symm
  change Measurable (({p}ᶜ : Set X).domRestrict (D.grad u))
  rw [eq]
  exact h.comp measurable_subtypeVal

variable [SigmaCompactSpace X]

theorem mem_off [T2Space X] (hk : HasCompactSupport u)
    (hu : ∀ x,x ≠ p → D.C u x) (hs : IsClosed S) (he : p ∉ S) :
    MemLp (D.grad u) 2 (D.μ.restrict S) := by
  obtain ⟨v,hv,h⟩ := truncate hk hu hs he
  apply (hv.mem.restrict S).ae_eq
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact D.grad_congr (h x hx)

end Surface

end ANNS.ChapterIII.Uniformization
