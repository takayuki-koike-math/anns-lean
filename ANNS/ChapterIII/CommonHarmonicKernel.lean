module

public import ANNS.ChapterIII.HodgeKernelEnergy

/-! # ANNS III.2.125. Exact forms for any of the three differentials are orthogonal to the common kernel -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)

variable [T2Space X] [CompactSpace X]


theorem killed_by_all (hg : g.Kahler) {z : P.MixedForm ⊤} (hz : box g u.metric ⊤ z = 0) :
    anti P ⊤ z = 0 ∧ antiDag g u.metric ⊤ z = 0 ∧
    hol u.metric ⊤ z = 0 ∧ holDag g P ⊤ z = 0 ∧
    u.metric.connection.D ⊤ z = 0 ∧ totalDag g u.metric ⊤ z = 0 := by
  obtain ⟨a,b⟩ := (anti_kernel g u.metric z).mp hz
  obtain ⟨c,d⟩ := (hol_kernel g u.metric z).mp (by rw [← flat_boxes g u hg,hz])
  exact ⟨a,b,c,d,(total_kernel g u.metric z).mp ((total_zero_iff g u hg z).mpr hz)⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem exact_perp {D B : Module.End ℂ (P.MixedForm ⊤)}
    (e : Formal g h D B) {z v : P.MixedForm ⊤} (hz : B z = 0)
    (hv : v ∈ LinearMap.range D) : l2 g h z v = 0 := by
  obtain ⟨a,rfl⟩ := hv
  rw [← e z a (Or.inl (compact_global z)),hz,l2_zero_left]

theorem coexact_zero {D B : Module.End ℂ (P.MixedForm ⊤)} (e : Formal g h D B)
    {v : P.MixedForm ⊤} (hc : D v = 0) (he : v ∈ LinearMap.range B) : v = 0 := by
  obtain ⟨a,rfl⟩ := he
  apply l2_definite g h (compact_global _)
  rw [e a _ (Or.inl (compact_global a)),hc,l2_zero_right]

def harmonicPerp (v : P.MixedForm ⊤) : Prop :=
  ∀ z : P.MixedForm ⊤, box g h ⊤ z = 0 → l2 g h z v = 0

theorem perpendicular_of_exact (hg : g.Kahler) {v : P.MixedForm ⊤}
    (hv : v ∈ LinearMap.range (u.metric.connection.D ⊤) ∨
      v ∈ LinearMap.range (hol u.metric ⊤) ∨ v ∈ LinearMap.range (anti P ⊤)) :
    harmonicPerp g u.metric v := by
  intro z hz
  obtain ⟨_,a,_,d,_,e⟩ := killed_by_all g u hg hz
  rcases hv with H|H|H
  · exact exact_perp g u.metric (total_formal g u.metric) e H
  · exact exact_perp g u.metric (hol_formal g u.metric) d H
  · exact exact_perp g u.metric (anti_formal g u.metric) a H

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
