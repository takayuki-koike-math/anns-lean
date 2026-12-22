module

public import ANNS.ChapterIII.RiemannianPointFrame
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # ANNS III.2.107. Constructing the underlying smooth Riemannian metric on the actual tangent bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

/-- The metric is defined on the existing real tangent spaces. Its transition
law is the pullback of the pointwise Hermitian matrix by the complex Jacobian. -/
def riemannian :
    letI := h.charted
    letI := h.real ∞
    ContMDiffRiemannianMetric T ∞ (H n) (fun x : X ↦ TangentSpace T x) := by
  let := h.charted
  let := h.real ∞
  refine {
    inner := fun x ↦ a.atPoint x
    symm := fun x u v ↦ g_symm (a.property.1 x).isHermitian
      (tangentSpaceCastModel T x v) (tangentSpaceCastModel T x u)
    pos := fun x u hu ↦ g_pos (a.property.1 x) _
      ((tangentSpaceCastModel T x).map_ne_zero_iff.mpr hu)
    isVonNBounded := a.atPoint_bounded
    contMDiff := ?_ }
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  let m := fun w ↦ realMatrix (h.matrixIn a.val (h.coord p) w)
  have hs : ContMDiffAt T 𝓘(ℝ,H n →L[ℝ] H n →L[ℝ] ℝ) ∞ m (h.coord p p) :=
    contMDiffAt_iff_contDiffAt.mpr (a.real_smooth (h.admitted _) ((h.coord p).map_source (h.mem p)))
  have hm : ContMDiffAt T T ∞ (h.coord p) p := contMDiffAt_extChartAt (I := T)
  apply (hs.comp p hm).congr_of_eventuallyEq
  filter_upwards [(h.coord p).open_source.eventually_mem (h.mem p)] with y hy
  have hx : y ∈ (chartAt (H n) p).source := hy
  ext v w
  rw [inCoordinates_apply_eq₂ hx hx (mem_univ y)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  simp only [← (trivializationAt (H n) (TangentSpace T) p).symmL_apply (R := ℝ) hx]
  exact a.coordinate_inner p y hy v w

abbrev bundle :
    letI := h.charted
    RiemannianBundle (fun x : X ↦ TangentSpace T x) :=
  letI := h.charted
  letI := h.real ∞
  ⟨a.riemannian.toRiemannianMetric⟩

theorem bundle_eq :
    letI := h.charted
    letI := a.bundle
    ∀ (x : X) (v w : TangentSpace T x), ⟪v,w⟫_ℝ = a.realPair x v w := by
  let := h.charted
  let := a.bundle
  exact fun _ _ _ ↦ rfl

theorem smooth_bundle :
    letI := h.charted
    letI := h.real ∞
    letI := a.bundle
    IsContMDiffRiemannianBundle T ∞ (H n) (fun x : X ↦ TangentSpace T x) := by
  unfold bundle
  infer_instance

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
