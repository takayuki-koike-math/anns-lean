module

public import ANNS.ChapterIII.PerturbedHermitianMetric

/-! # ANNS III.2.111. Pointwise comparison of real tangent norms -/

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

variable (b : Metric h)
open HodgeVolume Bidegree.FiberHodge
set_option backward.defeqAttrib.useBackward true

theorem perturb_real (x : X) (t : ℝ) (v : H n) :
    t^2 * OneOne.g (b.val x) v v ≤ OneOne.g ((a.perturb b t).val x) v v := by
  have hm : 0 ≤ (OneOne.h (a.val x) v v).re :=
    (Complex.le_def.mp (h_semidef (a.property.1 x).posSemidef v)).1
  rw [perturb_apply,g_eq,g_eq,h_matrix,h_matrix,Matrix.add_mulVec,
    Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,← h_matrix,← h_matrix,
    Complex.add_re,Complex.smul_re,smul_eq_mul]
  linarith

abbrev tNorm (x : X) :
    letI := h.charted
    TangentSpace T x → ℝ :=
  letI := h.charted
  letI := a.bundle
  fun v ↦ ‖v‖

theorem tNorm_sq :
    letI := h.charted
    ∀ (x : X) (v : TangentSpace T x),
    (a.tNorm x v)^2 = OneOne.g (a.val x)
      (tangentSpaceCastModel T x v) (tangentSpaceCastModel T x v) := by
  let := h.charted
  let := a.bundle
  intro x v
  exact (real_inner_self_eq_norm_sq v).symm.trans (a.bundle_eq x v v)

theorem perturb_tNorm {t : ℝ} (ht : 0 < t) :
    letI := h.charted
    ∀ (x : X) (v : TangentSpace T x),
    b.tNorm x v ≤ t⁻¹ * (a.perturb b t).tNorm x v := by
  let := h.charted
  intro x v
  rw [le_inv_mul_iff₀ ht]
  apply le_of_sq_le_sq _ (by let := (a.perturb b t).bundle; exact norm_nonneg v)
  rw [mul_pow,tNorm_sq,tNorm_sq]
  exact a.perturb_real b x t _

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
