module

public import ANNS.ChapterIII.NadelLocalOrder
public import ANNS.ChapterIII.DbarSolution

/-! # ANNS III.2.134. Analytic representatives in a single coordinate chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy CauchyRiemann
open scoped ContDiff
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n : ℕ}
    (c : Center A x n)

def imageOpen : Opens (model n) :=
  ⟨space (Fin (n+1)) ⁻¹' c.e.target,c.e.open_target.preimage (space _).continuous⟩

def coordinates (y : X) : model n := (space _).symm (c.e y)

theorem coordinates_center : coordinates c x = 0 := by
  rw [coordinates,c.zero,map_zero]

theorem origin_mem : (0 : model n) ∈ imageOpen c := by
  change space _ 0 ∈ c.e.target
  rw [map_zero]
  exact c.target

theorem in_image {y : X} (hy : y ∈ c.e.source) : coordinates c y ∈ imageOpen c := by
  change space _ ((space _).symm (c.e y)) ∈ c.e.target
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact c.e.map_source hy

theorem parameters_inv {y : X} (hy : y ∈ c.e.source) :
    parameter c (coordinates c y) = y := by
  simp only [parameter,coordinates,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,
    c.e.left_inv hy]

theorem coordinates_inv {z : model n} (hz : z ∈ imageOpen c) :
    coordinates c (parameter c z) = z := by
  change space (Fin (n+1)) z ∈ c.e.target at hz
  simp only [parameter,coordinates,Function.comp_apply,c.e.right_inv hz,
    ContinuousLinearEquiv.symm_apply_apply]

theorem parameter_continuous : ContinuousOn (parameter c) (imageOpen c) :=
  c.e.continuousOn_symm.comp (space _).continuous.continuousOn (fun _ h ↦ h)

theorem good_at {y : X} (hy : y ∈ c.e.source) {h : model n → ℂ}
    (hh : AnalyticOnNhd ℂ h (imageOpen c)) :
    A.Good (h ∘ coordinates c) y :=
  by
    have hcoord : A.Good (coordinates c) y :=
      (c.good hy).postcomp (g := (space (Fin (n+1))).symm) ((space (Fin (n+1))).symm.analyticAt (c.e y))
    exact hcoord.postcomp (g := h) (hh _ (in_image c hy))

theorem weak_section (hs : ∀ y, y ∈ c.e.source)
    (f : X → ℂ) (hw : WeakSolution (imageOpen c) (f ∘ parameter c)) :
    ∃ F : A.Ring ⊤, Atlas.extend F ∘ parameter c
      =ᵐ[volume.restrict (imageOpen c : Set _)] f ∘ parameter c := by
  obtain ⟨h,hh,he⟩ := (weak_iff_analytic_representative (imageOpen c).isOpen).mp hw
  let F := A.ofGood ⊤ (h ∘ coordinates c) (fun y _ ↦ good_at c (hs y) hh)
  refine ⟨F,?_⟩
  filter_upwards [he,ae_restrict_mem (imageOpen c).isOpen.measurableSet] with z hz hi
  exact (Atlas.extend_eq F ⟨parameter c z,trivial⟩).trans
    ((congrArg h (coordinates_inv c hi)).trans hz)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
