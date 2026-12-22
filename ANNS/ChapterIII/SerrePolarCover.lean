module

public import ANNS.ChapterIII.SerreCompactPolar

/-! # ANNS III.2.132. Every unit polar comes from a totally bounded set in a Banach stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E]

variable [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The closed unit polar, as a subset of the strong dual. -/
def unitPolar (p : Seminorm ℂ E) (hp : Continuous p) : Set (StrongDual ℂ E) :=
  polarMap p hp '' Metric.closedBall 0 1

theorem unitPolar_le {p : Seminorm ℂ E} {hp : Continuous p}
    {f : StrongDual ℂ E} (hf : f ∈ unitPolar p hp) (x : E) : ‖f x‖ ≤ p x := by
  obtain ⟨g,hg,rfl⟩ := hf
  have b : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hg
  exact (norm_control p g x).trans (mul_le_of_le_one_left (norm_nonneg (gaugeId p x)) b)

theorem unitPolar_witness (p : Seminorm ℂ E) (h : Continuous p) (x : E) :
    ∃ f ∈ unitPolar p h, ‖f x‖ = p x := by
  obtain ⟨u,a,b⟩ := norm_witness p x
  exact ⟨_,mem_image_of_mem (polarMap p h) (show u ∈ Metric.closedBall 0 1 by
    simpa [Metric.mem_closedBall] using a),b⟩

variable [PolynormableSpace ℂ E]

theorem IsSchwartz.polar_cover (s : IsSchwartz E) (p : Seminorm ℂ E) (h : Continuous p) :
    ∃ (q : Seminorm ℂ E) (b : Continuous q) (D : Set (Polar q)),
      TotallyBounded D ∧ unitPolar p h = polarMap q b '' D := by
  obtain ⟨q,b,i,t⟩ := s.finiteNets h
  refine ⟨q,b,_,t.polar_totallyBounded i,?_⟩
  rw [image_image]
  rfl

end ANNS.ChapterIII.SupportDuality
