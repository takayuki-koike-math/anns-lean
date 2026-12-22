module

public import ANNS.ChapterIII.OhsawaCurrentTests
public import ANNS.ChapterIII.L2GraphCurrent

/-! # ANNS III.2.196. A closed set of distributionally exact forms inside the Hilbert kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open ANNS.NonnegativeCohomology Dolbeault
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)

omit [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem cycle_eq_zero (z : cycles (P.currentDbar ⊤ p) (q+1)) :
    classOf (P.currentDbar ⊤ p) (fun _ v => P.currentDbar_square v) (q+1) z = 0 ↔
      ∃ u, P.currentDbar ⊤ p q u = z.val := by
  change Submodule.Quotient.mk z = (0 : DolK P p (q+1)) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ u, boundary (P.currentDbar ⊤ p) (fun _ v => P.currentDbar_square v) q u = z) ↔ _
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def closed_distribution (hc : g.Complete) (p q : ℕ) :
    (Hodge.dolbeault g h p q).ker →ₗ[ℂ] cycles (P.currentDbar ⊤ p) q :=
  ((asDistribution g h p q).comp (Hodge.dolbeault g h p q).ker.subtype).codRestrict _
    (fun u => (distribution_graph g h hc (graph_zero.mpr u.property)).trans (map_zero _))

theorem closed_distribution_exact (hc : g.Complete) (p q : ℕ)
    [FiniteDimensional ℂ (DolK P p (q+1))] :
    IsClosed {z : (Hodge.dolbeault g h p (q+1)).ker |
      ∃ u, P.currentDbar ⊤ p q u = asDistribution g h p (q+1) z.val} := by
  let C := FormTopology.canonical P
  let : CompleteSpace (Hodge.dolbeault g h p (q+1)).ker :=
    (Operator.isClosed_ker _ (dolbeault_closed g h p (q+1))).completeSpace_coe
  refine closed_exact (P.currentDbar ⊤ p q) _ (closed_distribution g h hc p (q+1))
    (classOf (P.currentDbar ⊤ p) (fun _ v => P.currentDbar_square v) (q+1))
    (Submodule.mkQ_surjective _) cycle_eq_zero _ (separates p (q+1) C.cover_top)
    (weak_sums p q C.cover_top) ?_
  rintro ⟨i,j,η⟩
  exact (distribution_continuous g h ⟨C.chart i,le_top⟩ p (q+1) j η).comp continuous_subtypeVal

end ANNS.ChapterIII.Ohsawa.ClosedRange

