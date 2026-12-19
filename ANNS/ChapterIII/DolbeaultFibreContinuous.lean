module

public import ANNS.ChapterIII.DolbeaultTestFibre

/-! # ANNS III.2.120. Continuity of each Hilbert fibre value in the compact-open smooth topology -/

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


open ANNS.FrechetClosedGraph
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem atFibre_continuous_chart (a : P.Inside ⊤) (z : a.val.domain) :
    Continuous (fun v : D.Global p q ↦ atFibre g h p q (a.val.e.symm z) (globalTest D p q v)) := by
  let y := a.val.e.symm z
  let R := readFibre g h p q a z
  let f := (atFibre g h p q y).comp (globalTest D p q).toLinearMap
  apply continuous_of_graph_closed (f.restrictScalars ℝ)
  have he : ((f.restrictScalars ℝ).graph : Set (D.Global p q × Fibre g h p q y)) =
      {w | ∀ i,R w.2 i = Form.point (D.readForm p q w.1) a.val y i} := by
    ext w
    change w.2 = f w.1 ↔ ∀ i, _ = _
    rw [← (readFibre_injective g h p q a z).eq_iff,funext_iff]
    exact forall_congr' fun i ↦ by rw [show R (f w.1) i = _ from readFibre_form g h D p q a z w.1 i]
  rw [he,ofPred_forall]
  refine isClosed_iInter fun i ↦ Cover.closed_eq _ _ ?_ ?_
  · intro d
    let l := d.comp ((LinearMap.proj i).comp R)
    exact l.continuous_of_finiteDimensional.comp continuous_snd
  · exact fun d ↦ (D.point_continuous p q a.val (a.val.from_domain z.property) i d).comp
      continuous_fst

theorem atFibre_continuous (x : X) :
    Continuous (fun v : D.Global p q ↦ atFibre g h p q x (globalTest D p q v)) := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have he : a.val.e.symm z = x := a.val.e.left_inv (a.val.source ha)
  rw [← he]
  exact atFibre_continuous_chart g h D p q a z

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
