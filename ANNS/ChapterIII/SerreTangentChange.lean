module

public import ANNS.ChapterIII.SerreTangentMetric

/-! # ANNS III.2.121. The tangent cocycle gives the metric in all chosen coordinates -/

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

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation

open Bidegree.WithFrame.Connection OneOne Atlas.Pure NormalCoordinates
open scoped ComplexOrder Matrix ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

namespace Hermitian
variable {h} (H₀ : (bundle h).data.Metric)

theorem entry_pair (p : X) {x : X} (hx : x ∈ (h.coord p).source) (u v : H n) :
    H₀.form x ((bundle h).data.write p x u) ((bundle h).data.write p x v) =
      star v ⬝ᵥ (entry H₀ p x)ᵀ *ᵥ u := by
  have hx' := (h.coord p).map_source hx
  have he := H₀.frame_pair (windowDisplay h p) ⟨_,domain p hx'⟩ u v
  change H₀.form ((h.coord p).symm (h.coord p x))
    (((bundle h).data.localFrame p).write ((h.coord p).symm (h.coord p x)) u)
    (((bundle h).data.localFrame p).write ((h.coord p).symm (h.coord p x)) v) =
      star v ⬝ᵥ evalM ⟨_,domain p hx'⟩ n (H₀.M (windowDisplay h p)) *ᵥ u at he
  erw [← entry_frame H₀ p hx',(h.coord p).left_inv hx,
    (bundle h).data.write_localFrame (i := p) hx,(bundle h).data.write_localFrame (i := p) hx] at he
  exact he

theorem entry_change (p x : X) (hp : x ∈ (h.coord p).source) :
    pull (central H₀ x) ((bundle h).data.transition x p x).val = entry H₀ p x := by
  apply Matrix.ext
  intro i j
  erw [OneOne.pull,Matrix.transpose_apply,gram_entry,central,← entry_pair H₀ x (h.mem x),
    (bundle h).data.transition_apply (i := x) (j := p) (h.mem x) hp,
    (bundle h).data.transition_apply (i := x) (j := p) (h.mem x) hp,
    (bundle h).data.write_read (i := x) (h.mem x),(bundle h).data.write_read (i := x) (h.mem x)]
  rfl

theorem chosen (p : X) {z : H n} (hz : z ∈ (h.coord p).target) :
    h.matrixIn (central H₀) (h.coord p) z = entry H₀ p ((h.coord p).symm z) := by
  have he := entry_change H₀ p _ ((h.coord p).map_target hz)
  rw [velocity_matrix h p _ ((h.coord p).map_target hz) (h.mem _),(h.coord p).right_inv hz] at he
  exact he

end Hermitian

end Tangent

end ANNS.ChapterIII.ComplexGeometry
