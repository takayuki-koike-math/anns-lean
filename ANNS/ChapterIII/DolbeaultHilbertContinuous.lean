module

public import ANNS.ChapterIII.DolbeaultFibreContinuous

/-! # ANNS III.2.120. The inclusion of smooth forms in L² is continuous by the closed graph theorem -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)


def inclusionL : D.Global p q →L[ℂ] L2Forms g h p q where
  toLinearMap := (embed g h p q).comp (globalTest D p q).toLinearMap
  cont := by
    let F := (embed g h p q).comp (globalTest D p q).toLinearMap
    apply ANNS.FrechetClosedGraph.continuous_of_graph_closed (F.restrictScalars ℝ)
    apply isClosed_of_closure_subset
    intro w hw
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hw
    have he : Tendsto (fun i ↦ embed g h p q (globalTest D p q (s i).1)) atTop (𝓝 w.2) :=
      ((continuous_snd.tendsto w).comp ht).congr (fun i ↦ hs i)
    obtain ⟨σ,hσ,hlim⟩ := subsequence_ae g h he (sectionOf_rep g h w.2)
    change w.2 = embed g h p q (globalTest D p q w.1)
    apply (represents_eq_iff g h (sectionOf_rep g h w.2) (represents_test g h _)).mpr
    filter_upwards [hlim] with x hx
    exact tendsto_nhds_unique hx
      (((atFibre_continuous g h D p q x).tendsto w.1).comp (((continuous_fst.tendsto w).comp ht).comp hσ.tendsto_atTop))

theorem inclusionL_apply (v : D.Global p q) :
    inclusionL g h D p q v = embed g h p q (globalTest D p q v) := rfl

theorem inclusionL_injective : Injective (inclusionL g h D p q) :=
  (embed_injective g h p q).comp (globalTest D p q).injective

theorem inclusionL_dense : DenseRange (inclusionL g h D p q) := by
  intro x
  refine closure_mono ?_ (embed_dense g h p q x)
  rintro _ ⟨u,rfl⟩
  exact ⟨(globalTest D p q).symm u,by rw [inclusionL_apply,LinearEquiv.apply_symm_apply]⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
