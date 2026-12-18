module

public import ANNS.ChapterIII.PlaneAccumulation

/-! # ANNS III.2.32. Closed subsets that cannot support a closed analytic subspace -/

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

namespace PlaneAnalytic

open ANNS.ChapterIII.Vanishing
variable {D L : Set ℂ} {a : ℂ}

theorem not_analytic_at_boundary (hf : ∃ᶠ z in 𝓝[≠] a, z ∈ L) (ha : a ∈ closure Lᶜ) :
    ¬ line.AnalyticSubset L := by
  intro h
  have hi := interior_of_accumulation (analyticIn_univ.mpr h) (mem_univ a) hf
  exact (mem_closure_iff_frequently.mp ha).and_eventually
    (mem_interior_iff_mem_nhds.mp hi) |>.exists.elim (fun _ h ↦ h.1 h.2)

def NoClosedModel (L : Set ℂ) : Prop :=
  ¬ ∃ J : DefiningIdeal line.object, J.IsCoherent ∧ J.support = L

theorem no_closed_model (h : ¬ line.AnalyticSubset L) : NoClosedModel L := by
  rintro ⟨J,hj,rfl⟩
  exact h (DefiningIdeal.analytic_support line J hj.1)

theorem sequence : ¬ line.AnalyticSubset sequenceSet :=
  not_analytic_at_boundary sequence_cluster sequence_exterior

theorem closed_disk : ¬ line.AnalyticSubset disk :=
  not_analytic_at_boundary (disk_cluster (a := 1) norm_one.le) (disk_exterior norm_one)

abbrev openDisc : Opens ℂ := ⟨Metric.ball 0 1,Metric.isOpen_ball⟩

theorem openDisc_manifold : IsComplexManifold (line.object.restrict openDisc) :=
  example_2_3_open line.manifold _

theorem example_2_32 :
    IsClosed sequenceSet ∧ ¬ line.AnalyticSubset sequenceSet ∧ NoClosedModel sequenceSet ∧
    IsClosed disk ∧ ¬ line.AnalyticSubset disk ∧ NoClosedModel disk ∧
    IsComplexManifold (line.object.restrict openDisc) :=
  ⟨sequenceSet_closed,sequence,no_closed_model sequence,
    Metric.isClosed_closedBall,closed_disk,no_closed_model closed_disk,openDisc_manifold⟩

end PlaneAnalytic

end Atlas

end ANNS.ChapterIII.ComplexGeometry
