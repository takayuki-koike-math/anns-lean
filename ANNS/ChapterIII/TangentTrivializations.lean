module

public import ANNS.ChapterIII.VelocityCharts
public import ANNS.ChapterIII.LinearProductCharts

/-! # ANNS III.2, (139). The holomorphic frame changes of mathlib's tangent bundle -/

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

open Atlas Bundle BundleAtlas

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

/-- The topology is supplied by the tangent bundle core of the complex manifold. -/
def total (h : A.Pure n) : TopCat.{0} :=
  letI := h.charted
  letI := h.complex 1
  TopCat.of (TangentBundle 𝓘(ℂ,H n) X)

abbrev proj (z : total h) : X :=
  letI := h.charted
  (show TangentBundle 𝓘(ℂ,H n) X from z).proj

def frame (h : A.Pure n) (p : X) : Trivialization (H n) (proj h) :=
  letI := h.charted
  letI := h.complex 1
  trivializationAt (H n) (TangentSpace 𝓘(ℂ,H n)) p

theorem base (p : X) : (frame h p).baseSet = (h.coord p).source := rfl

theorem cover (x : X) : ∃ p, x ∈ (frame h p).baseSet := ⟨x,h.mem x⟩

theorem change (p q : X) :
    Acts (frame h p) (frame h q) (h.velocity p q) := by
  let := h.charted
  let := h.complex 1
  intro z hz w
  rw [← h.holomorphic_velocity]
  let t (x : X) := trivializationAt (H n) (TangentSpace 𝓘(ℂ,H n)) x
  have he : z ∈ (t p).baseSet ∩ (t q).baseSet := hz
  exact (Trivialization.apply_symm_apply_eq_coordChangeL (R := ℂ) (t p) (t q) he w).trans
    (congrArg (Prod.mk z) ((tangentBundleCore 𝓘(ℂ,H n) X).localTriv_coordChange_eq
      (achart _ p) (achart _ q) he w))

theorem compatible : BundleAtlas.Holomorphic A (plain n) (frame h) :=
  fun p q ↦ (change h p q).compatible fun _ hz ↦ h.velocity_good hz

end Tangent

end ANNS.ChapterIII.ComplexGeometry
