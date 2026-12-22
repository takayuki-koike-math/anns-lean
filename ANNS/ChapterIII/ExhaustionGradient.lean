module

public import ANNS.ChapterIII.ExhaustionMetric
public import ANNS.ChapterIII.PerturbedTangentNorm
public import ANNS.ChapterIII.ExtendedGradient

/-! # ANNS III.2.113. Closedness and the derivative bound for the exhaustion metric -/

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

open Plurisubharmonic Plurisubharmonic.Chain Plurisubharmonic.Strict
open Levi Hypersurface
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

variable {φ : X → ℝ} (hφ : PshExhaustion A φ) {s : ℝ} (hs : ∀ x,1 ≤ φ x + s)

theorem ofExhaustion_kahler (ha : a.Kahler) : (a.ofExhaustion hφ hs).Kahler := by
  intro x
  apply ((a.ofExhaustion hφ hs).at_point_iff x).mpr
  have he := a.boosted_chart hφ s (h.admitted x) ((h.coord x).map_source (h.mem x))
  have ht : NormalCoordinates.form (h.matrixIn (a.ofExhaustion hφ hs).val (h.coord x)) =ᶠ[𝓝 (h.coord x x)]
      NormalCoordinates.form (h.matrixIn a.val (h.coord x) +
        matrix (shifted s ∘ (φ ∘ (h.coord x).symm))) := by
    filter_upwards [he] with y hy
    change NormalCoordinates.form (h.matrixIn (a.boosted (φ := φ) s) (h.coord x)) y = _
    simp only [NormalCoordinates.form,hy]
  rw [ht.extDeriv_eq]
  have hz := (h.coord x).map_source (h.mem x)
  exact add_hessian_closed ((shifted_smooth s).contDiffAt.comp _ (hφ.coord_smooth (h.admitted x) hz))
    (a.property.2 _ (h.admitted x) _ hz) ((a.at_point_iff x).mp (ha x))

theorem ofExhaustion_bound :
    letI := h.charted
    ∀ (x : X) (v : TangentSpace T x),
      ‖mfderiv T 𝓘(ℝ,ℝ) φ x v‖ ≤ (a.ofExhaustion hφ hs).tNorm x v := by
  let := h.charted
  intro x v
  have hx := ((h.realCAt_iff).mp (hφ.smooth x trivial)).mdifferentiableAt (by simp)
  have he : mfderiv T 𝓘(ℝ,ℝ) φ x v =
      fderiv ℝ (φ ∘ (h.coord x).symm) (h.coord x x) (tangentSpaceCastModel T x v) := by
    unfold mfderiv
    rw [ite_eq_left hx,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  apply le_of_sq_le_sq _ (by let := (a.ofExhaustion hφ hs).bundle; exact norm_nonneg v)
  rw [norm_tangentSpace_vectorSpace,he,tNorm_sq]
  change ‖fderiv ℝ (φ ∘ (h.coord x).symm) (h.coord x x) (tangentSpaceCastModel T x v)‖ ^ 2 ≤ _
  rw [Real.norm_eq_abs,sq_abs]
  have hz := (h.coord x).map_source (h.mem x)
  exact shifted_bound (c := s) (zero_le_one.trans (hs _))
    ((hφ.coord_smooth (h.admitted x) hz).of_le (by simp)) (hφ.semipositive (h.admitted x) hz)
    (a.property.1 x).posSemidef _

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
