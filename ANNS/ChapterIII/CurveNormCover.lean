module

public import ANNS.ChapterIII.CurveDisplay

/-! # ANNS III.2.23. Constructing tangent metrics by one coefficient in several coordinates -/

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

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open FubiniStudy
open scoped TensorProduct ComplexConjugate ComplexOrder

variable {A : Atlas X} (h : A.Pure 1)

/-- All coordinates in this cover have the prescribed coefficient.
Only compatibility of the Jacobian factors has to be supplied. -/
structure RadialCover (h : A.Pure 1) (ι : Type) (c t : ℝ) where
  center : ι → X
  cover : ∀ x, ∃ i, x ∈ (h.coord (center i)).source
  positive : 0 < t
  target : ∀ i z, z ∈ (h.coord (center i)).target → 0 < radial c z
  change : ∀ i j x, x ∈ (h.coord (center i)).source → x ∈ (h.coord (center j)).source →
    coefficient c t (h.coord (center j) x) =
      ‖h.velocity (center j) (center i) x (Pi.single 0 1) 0‖ ^ 2 *
        coefficient c t (h.coord (center i) x)

namespace RadialCover

variable {h} {ι : Type} {c t : ℝ} (d : RadialCover h ι c t)

def data : Metric.NormData (bundle h).data ι where
  chart i := curveDisplay h (d.center i)
  value i x := coefficient c t (h.coord (d.center i) x)
  cover x := by
    obtain ⟨i,hi⟩ := d.cover x
    exact ⟨i,(curve_base _ _ _).mpr hi⟩
  pos i x hx := coeff_pos d.positive
    (d.target _ _ ((h.coord _).map_source ((curve_base _ _ _).mp hx)))
  smooth i := by
    let p := d.center i
    refine ((coeff_smooth c t).mono (t := (curveDisplay h p).domain.1)
      (fun z hz ↦ d.target i z ((curve_domain _ _ _).mp hz))).congr ?_
    intro z hz
    exact congrArg (coefficient c t) ((h.coord p).right_inv ((curve_domain _ _ _).mp hz))
  change i j x hi hj := by
    have h₁ := (curve_base _ _ _).mp hi
    have h₂ := (curve_base _ _ _).mp hj
    rw [curve_coeff h h₂ h₁]
    exact d.change i j x h₁ h₂

def metric : (bundle h).data.Metric := d.data.metric

theorem length (i : ι) {x : X} (hx : x ∈ (h.coord (d.center i)).source) :
    d.metric.lengthSq (curveDisplay h (d.center i)) x = coefficient c t (h.coord (d.center i) x) :=
  d.data.length i ((curve_base _ _ _).mpr hx)

theorem in_coord (i : ι) {z : H 1} (hz : z ∈ (h.coord (d.center i)).target) :
    d.metric.lengthSq (curveDisplay h (d.center i)) ((h.coord (d.center i)).symm z) =
      coefficient c t z := by
  rw [d.length i ((h.coord _).map_target hz),(h.coord _).right_inv hz]

end RadialCover

end Tangent

end ANNS.ChapterIII.ComplexGeometry
