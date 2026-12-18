module

public import ANNS.ChapterIII.ChangeOfSource
public import ANNS.ChapterIII.ParabolaCoordinate
public import ANNS.ChapterIII.NoSquareRoot

/-! # ANNS III.2.42. Example III.2.42 on the actual curve, including the global obstruction -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

theorem projection_branched : Branched smooth.atlas line projection {0} 2 := by
  rw [projection_eq]
  exact branched.comp coordinate

theorem central_fibre : projection ⁻¹' {0} = {point 0} := by
  rw [projection_eq,Set.preimage_comp,point_zero]
  exact Set.ext fun p ↦ (coordinate.e.injective.eq_iff (a := p) (b := point 0))

theorem ramifies : ¬ LocalIso smooth.atlas line projection (point 0) := by
  rw [projection_eq,localIso_comp_iff]
  exact at_zero

theorem projection_connected {r : ℝ} (hr : 0 < r) :
    IsConnected (projection ⁻¹' punctured r) := by
  rw [projection_eq,Set.preimage_comp]
  exact coordinate.toHomeomorph.isConnected_preimage.mpr (connected hr)

theorem no_branch {r : ℝ} (hr : 0 < r) {s : ℂ → curve} (hs : ContinuousOn s (punctured r))
    (he : ∀ z ∈ punctured r, projection (s z) = z) : False := by
  rw [projection_eq] at he
  exact no_section hr (coordinate.hol.continuous.comp_continuousOn hs) he

theorem example_2_42 :
    smooth.atlas.Pure 1 ∧ Branched smooth.atlas line projection {0} 2 ∧
    projection ⁻¹' {0} = {point 0} ∧ ¬ LocalIso smooth.atlas line projection (point 0) ∧
    ∀ r : ℝ, 0 < r → IsConnected (projection ⁻¹' punctured r) :=
  ⟨pure,projection_branched,central_fibre,ramifies,fun _ hr ↦ projection_connected hr⟩

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
