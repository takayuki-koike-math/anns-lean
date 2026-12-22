module

public import ANNS.ChapterIII.ExhaustionMetric
public import ANNS.ChapterIII.PerturbedLengthDistance

/-! # ANNS III.2.113. The path length proof of a Lipschitz bound on every component -/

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

open MeasureTheory
open scoped ENNReal

theorem controls_distance {φ : X → ℝ} (hf : A.RealCOn ∞ φ univ)
    (hb :
      letI := h.charted
      ∀ (x : X) (v : TangentSpace T x),‖mfderiv T 𝓘(ℝ,ℝ) φ x v‖ ≤ a.tNorm x v)
    (x y : X) : edist (φ x) (φ y) ≤ a.lengthSep x y := by
  let := h.charted
  let := h.real ∞
  let := a.bundle
  have hp : ContMDiff T 𝓘(ℝ,ℝ) 1 φ := ((h.realCOn_iff).mp hf).of_le (by simp)
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ,ℝ))]
  unfold lengthSep
  simp only [riemannianEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ iInf_le_of_le (γ.map hp.continuous) ?_
  have hm : ContMDiff _ 𝓘(ℝ,ℝ) 1 (γ.map hp.continuous) := hp.comp hγ
  refine iInf_le_of_le hm (lintegral_mono fun t ↦ ?_)
  rw [Path.map_coe,mfderiv_comp t (hp.mdifferentiable one_ne_zero _)
    (hγ.mdifferentiable one_ne_zero _)]
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hb (γ t) (mfderiv (𝓡∂ 1) T γ t 1))

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
