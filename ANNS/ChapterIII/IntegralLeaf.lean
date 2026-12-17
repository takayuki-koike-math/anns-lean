module

public import ANNS.ChapterIII.LeafParameters
public import ANNS.ChapterIII.PureCharts

/-! # ANNS III.2.10. Real integral leaves with their own manifold topology -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {M : Set X}
variable [ChartedSpace E L]

/-- Data of the given real integral immersion, written in the charts of the exercise.
The last condition says exactly that the image of the tangent map is HM.
No existence of a foliation is needed to put complex coordinates on a given leaf. -/
structure Integral (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E L]
    (A : Atlas X) (M : Set X) (ι : L → X) (n : ℕ) : Prop where
  pure : A.Pure n
  continuous : Continuous ι
  horizontal : ∀ (q : L) (b : OpenPartialHomeomorph X (H n)), A.Admits ⟨n,b⟩ →
    ∀ z ∈ parameterSet (chartAt E q) b ι,
      HorizontalAt (hypersurface b M) (b ∘ ι ∘ (chartAt E q).symm) z

namespace Integral

theorem into (h : Integral E A M ι n) (p : L) : ι p ∈ M := by
  let b := h.pure.coord (ι p)
  have hb : ι p ∈ b.source := h.pure.mem _
  have ha := mem_chart_source E p
  obtain ⟨ρ,hr,_⟩ := (h.horizontal p b (h.pure.admitted _) _ (parameter_mem ha hb)).tangency
  have he : b.symm (b (ι ((chartAt E p).symm (chartAt E p p)))) ∈ M := hr.mem.2
  rwa [(chartAt E p).left_inv ha,b.left_inv hb] at he

theorem projection (h : Integral E A M ι (m+1)) (p : L)
    {b : OpenPartialHomeomorph X (H (m+1))} (had : A.Admits ⟨m+1,b⟩)
    (hb : ι p ∈ b.source) :
    ∃ j : Fin (m+1), Bijective
      (fderiv ℝ ((omitCoord j) ∘ b ∘ ι ∘ (chartAt E p).symm) (chartAt E p p)) :=
  mini_exercise_2_10_i (h.horizontal p b had _ (parameter_mem (mem_chart_source E p) hb))

variable [FiniteDimensional ℝ E]

theorem charts (h : Integral E A M ι (m+1)) (p : L) :
    ∃ c : LeafChart A ι (m+1) m, p ∈ c.s.source ∧
      ∃ s : OpenPartialHomeomorph E (H m), c.s = (chartAt E p).trans s ∧
        (∀ u ∈ s.source, ContDiffAt ℝ ∞ s u) ∧
        (∀ z ∈ s.target, ContDiffAt ℝ ∞ s.symm z) := by
  let b := h.pure.coord (ι p)
  have hb : ι p ∈ b.source := h.pure.mem _
  have had : A.Admits ⟨m+1,b⟩ := h.pure.admitted _
  obtain ⟨j,hj⟩ := h.projection p had hb
  obtain ⟨c,hc,_,_,hs⟩ := projected_chart h.continuous (mem_chart_source E p)
    hb had (h.horizontal p b had) hj
  exact ⟨c,hc,hs⟩

def frame (h : Integral E A M ι (m+1)) (p : L) : LeafChart A ι (m+1) m :=
  (h.charts p).choose

theorem here (h : Integral E A M ι (m+1)) (p : L) : p ∈ (h.frame p).s.source :=
  (h.charts p).choose_spec.1

end Integral

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
