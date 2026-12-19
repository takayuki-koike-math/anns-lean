module

public import ANNS.ChapterIII.PerturbedTangentNorm

/-! # ANNS III.2.111. Comparison of the extended distances, componentwise and across components -/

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

open scoped ENNReal
open MeasureTheory

abbrev tangentSize (x : X) :
    letI := h.charted
    TangentSpace T x → ℝ≥0∞ :=
  letI := h.charted
  letI := a.bundle
  fun v ↦ ‖v‖ₑ

theorem size_eq :
    letI := h.charted
    ∀ (x : X) (v : TangentSpace T x),a.tangentSize x v = ENNReal.ofReal (a.tNorm x v) := by
  let := h.charted
  let := a.bundle
  intro x v
  exact (ofReal_norm v).symm

theorem perturb_size {t : ℝ} (ht : 0 < t) :
    letI := h.charted
    ∀ (x : X) (v : TangentSpace T x),
    b.tangentSize x v ≤ ENNReal.ofReal t⁻¹ * (a.perturb b t).tangentSize x v := by
  let := h.charted
  intro x v
  rw [size_eq,size_eq,← ENNReal.ofReal_mul (inv_pos.mpr ht).le]
  exact ENNReal.ofReal_le_ofReal (a.perturb_tNorm b ht x v)

abbrev lengthSep (x y : X) : ℝ≥0∞ :=
  letI := h.charted
  letI := h.real ∞
  letI := a.bundle
  riemannianEDist T x y

theorem perturb_distance {t : ℝ} (ht : 0 < t) (x y : X) :
    b.lengthSep x y ≤ ENNReal.ofReal t⁻¹ * (a.perturb b t).lengthSep x y := by
  let := h.charted
  let := h.real ∞
  have hn := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ht)).ne'
  unfold lengthSep
  simp only [riemannianEDist_def]
  rw [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine le_iInf fun hd ↦ iInf_le_of_le γ (iInf_le_of_le hd ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun u ↦ a.perturb_size b ht (γ u) _)

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
