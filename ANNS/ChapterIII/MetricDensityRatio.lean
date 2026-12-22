module

public import ANNS.ChapterIII.TopNormComparison
public import ANNS.ChapterIII.HermitianVolumeRegularity

/-! # ANNS III.2.110. Volume ratios and domination in point frames and all holomorphic coordinates -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace HodgeVolume

open MeasureTheory TopologicalSpace Atlas Atlas.Pure HolBundle.Presentation
open scoped ENNReal

variable {A : Atlas X} {b : A.Pure n}
    {c : OpenPartialHomeomorph X (H m)} {d : OpenPartialHomeomorph X (H k)}
    {S T : Set X} {x : X} (g : Fundamental.Metric b)

open Bidegree.FiberHodge

variable (g' : Fundamental.Metric b)

set_option backward.defeqAttrib.useBackward true

def Dominates (g' g : Fundamental.Metric b) : Prop :=
  ∀ x,(g'.val x - g.val x).PosSemidef

def ratio (x : X) : ℝ := (g'.val x).det.re / (g.val x).det.re

theorem det_pos (g : Fundamental.Metric b) (x : X) : 0 < (g.val x).det.re :=
  (Complex.pos_iff.mp (g.property.1 x).det_pos).1

theorem ratio_pos (x : X) : 0 < ratio g g' x := div_pos (det_pos g' x) (det_pos g x)

theorem det_real (g : Fundamental.Metric b) (x : X) :
    ((g.val x).det.re : ℂ) = (g.val x).det :=
  Complex.ext rfl (Complex.pos_iff.mp (g.property.1 x).det_pos).2

theorem ratio_det (x : X) : (ratio g g' x : ℂ) * (g.val x).det = (g'.val x).det := by
  rw [ratio,Complex.ofReal_div,det_real,det_real,div_mul_cancel₀ _ (g.property.1 x).det_pos.ne']

theorem dominates_chart (h : Dominates g' g) (hc : A.Admits ⟨m,c⟩) {z : H m} (hz : z ∈ c.target) :
    (baseEntries g' c z - baseEntries g c z).PosSemidef := by
  obtain rfl := (dim_target hc hz b).symm
  rw [baseEntries_eq,baseEntries_eq]
  have ht := (Sylvester.posSemidef_pull _ (b.toPoint_ne hc hz)).mpr (h (c.symm z))
  simpa only [matrixIn,pull,Matrix.transpose_sub,Matrix.mul_sub,Matrix.sub_mul] using ht

theorem ratio_chart (hc : A.Admits ⟨m,c⟩) {z : H m} (hz : z ∈ c.target) :
    (ratio g g' (c.symm z) : ℂ) * (baseEntries g c z).det = (baseEntries g' c z).det := by
  obtain rfl := (dim_target hc hz b).symm
  rw [baseEntries_eq,baseEntries_eq,matrixIn,matrixIn,det_pull,det_pull,mul_left_comm,ratio_det]

theorem ratio_factor (hc : A.Admits ⟨m,c⟩) {z : H m} (hz : z ∈ c.target) :
    ratio g g' (c.symm z) * factor g c z = factor g' c z := by
  rw [factor,factor,mul_left_comm,← ratio_chart g g' hc hz,Complex.re_ofReal_mul]

theorem ratio_reverse (x : X) : ratio g g' x * ratio g' g x = 1 :=
  div_mul_div_cancel₀ (det_pos g x).ne' |>.trans (div_self (det_pos g' x).ne')

theorem ratio_continuous : Continuous (ratio g g') := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let c := b.coord x
  have hc := b.admitted x
  have hx : x ∈ c.source := b.mem x
  have he := c.map_source hx
  have H (f : Fundamental.Metric b) :
      ContinuousAt (fun y ↦ factor f c (c y)) x :=
    ((factor_smooth f hc).continuousOn.continuousAt
      (c.open_target.mem_nhds he)).comp (c.continuousAt hx)
  refine ((H g').div (H g) (factor_pos g hc he).ne').congr ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  have hp := ratio_factor g g' hc (c.map_source hy)
  rw [c.left_inv hy] at hp
  exact (div_eq_iff (factor_pos g hc (c.map_source hy)).ne').mpr hp.symm

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
