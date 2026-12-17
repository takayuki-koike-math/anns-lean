module

public import ANNS.ChapterIII.MetricRecenter
public import ANNS.ChapterIII.KahlerCurve

/-! # ANNS III.2.6. Kähler normal coordinates in the given maximal atlas -/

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

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

theorem congr_formula {a b : H n → Mat n} (ha : Formula98 a) (he : a =ᶠ[𝓝 0] b) :
    Formula98 b := by
  intro i j
  apply (ha i j).congr' _ EventuallyEq.rfl
  filter_upwards [he] with y hy
  rw [hy]

/-- The pointwise version also gives the converse. Both estimates use the Euclidean sum
of squares in the new coordinates. -/
theorem Metric.normal_iff (a : Metric h) (x : X) :
    a.ClosedAt x ↔
      ∃ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ ∧ x ∈ c.source ∧ c x = 0 ∧
        Formula98 (h.matrixIn a.val c) := by
  constructor
  · intro ht
    let e := h.coord x
    have he := h.admitted x
    have hy := e.map_source (h.mem x)
    obtain ⟨Φ,h0,hx,hf,hg,hn⟩ := (remark_1_25 (a.property.2 e he _ hy)
      (a.real he hy) (a.in_frame he hy)).mp ((a.at_point_iff x).mp ht)
    obtain ⟨d,hd,hx',hd0,hg'⟩ := a.recenter he (h.mem x) hf hg h0 hx
    exact ⟨d,hd,hx',hd0,congr_formula hn hg'.symm⟩
  · rintro ⟨c,hc,hx,h0,hn⟩
    have hy := c.map_source hx
    rw [a.closed_iff hc hx]
    apply (remark_1_25 (a.property.2 c hc _ hy) (a.real hc hy) (a.in_frame hc hy)).mpr
    let Φ := between c c
    have hφ := transition hc hc
    have hv : 0 ∈ Φ.source := h0 ▸ at_point hx hx
    have he : Φ 0 = c x := by rw [← h0]; exact trans_at hx _
    refine ⟨Φ,hv,he,hφ.forward,hφ.backward,congr_formula hn ?_⟩
    rw [← h0]
    exact h.matrix_near _ hc hc (at_point hx hx)

theorem Metric.normal_coordinates (a : Metric h) (ha : a.Kahler) (x : X) :
    ∃ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ ∧ x ∈ c.source ∧ c x = 0 ∧
      Formula98 (h.matrixIn a.val c) := (a.normal_iff x).mp (ha x)

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
