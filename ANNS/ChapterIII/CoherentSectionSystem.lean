module

public import ANNS.ChapterIII.SectionComplex

/-! # III.2.166. Natural complex Fréchet spaces on all opens of a complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

/-- An arbitrary choice of covering presentations for every open. -/
abbrev System (M : SheafOfModules.{0} X.R) := ∀ U : Opens X, Cover M U

def system (m : Coherent X.R M) : System M := fun U ↦ (cover_exists m U).choose

theorem coefficient_embedding (m : Coherent X.R M) (U : Opens X)
    (i : (system m U).I) :
    let C := ((system m U).model i).source
    Topology.IsClosedEmbedding (Montel.samples C.P.A C.D) :=
  compact_open _ ((cover_exists m U).choose_spec i) _

namespace System

variable (D : System M) (B : System N)

abbrev topology (U : Opens X) : TopologicalSpace (Sec M U) := (D U).H.t

abbrev metric (U : Opens X) : MetricSpace (Sec M U) := (D U).H.space.metric

theorem metric_topology : (D.metric U).toUniformSpace.toTopologicalSpace = D.topology U := rfl

/-- The invariant complete metric is compatible with the quotient and gluing topology. -/
theorem properties (U : Opens X) :
    let _ := D.metric U
    IsUniformAddGroup (Sec M U) ∧ CompleteSpace (Sec M U) ∧
    SecondCountableTopology (Sec M U) ∧ ContinuousSMul ℝ (Sec M U) ∧
    ContinuousSMul ℂ (Sec M U) ∧ LocallyConvexSpace ℝ (Sec M U) ∧
    PolynormableSpace ℂ (Sec M U) := by
  let _ := D.metric U
  let _ := (D U).H.space.iso
  exact ⟨uniform_group,(D U).H.space.complete,(D U).H.count,(D U).H.smul,
    (D U).complex_continuous,(D U).H.convex,(D U).polynormable⟩

theorem agrees (C : Cover M U) : D.topology U = C.H.t := (D U).independent C

theorem isQuotient (P : Presentation M U) :
    let _ := D.topology U
    Topology.IsQuotientMap P.project := P.quotient_map (D U)

theorem continuous_res (i : V ≤ U) :
    let _ := D.topology U
    let _ := D.topology V
    Continuous (rst M i) := (D U).continuous_res (D V) i

theorem continuous_action (v : M ⟶ N) (U : Opens X) :
    let _ := D.topology U
    let _ := B.topology U
    Continuous (action v U) := (D U).continuous_action (B U) v

theorem compact_res (m : Coherent X.R M) (i : V ≤ U)
    (c : IsCompact (closure (V : Set X))) (k : closure (V : Set X) ⊆ U) :
    let _ := D.topology U
    let _ := D.topology V
    IsCompactOperator (rst M i) := (D U).compact_res (D V) m i c k

end System

end ANNS.ChapterIII.SectionTopology
