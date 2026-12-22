module

public import ANNS.ChapterIII.FlatHolDecomposition
public import ANNS.ChapterIII.ClosedAntiDecomposition

/-! # ANNS III.2.125. The double primitive and the vanishing coexact remainder, including both edges -/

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


def DoubleExact (v : P.MixedForm ⊤) (p q : ℕ) : Prop :=
  ∃ a : P.MixedForm ⊤, P.ofDegree (p-1) (q-1) a.val ∧
    (p = 0 ∨ q = 0 → a = 0) ∧ v = hol h ⊤ (anti P ⊤ a)

variable [MeasurableSpace X] [BorelSpace X]

theorem double_of_perp (hg : g.Kahler) {v : P.MixedForm ⊤}
    (hv : P.ofDegree p q v.val) (hc : u.metric.connection.D ⊤ v = 0)
    (ho : harmonicPerp g u.metric v) : DoubleExact u.metric v p q := by
  obtain ⟨hd,hb⟩ := (pure_closed_iff u.metric hv).mp hc
  obtain ⟨t,ht,ht',et⟩ := anti_primitive g u.metric hv hb ho
  by_cases hq : q = 0
  · refine ⟨0,fun _ _ _ ↦ Submodule.zero_mem _,fun _ ↦ rfl,?_⟩
    rw [et,ht' hq,map_zero,map_zero]
  obtain ⟨z,a,d,hz,ha,ha',e⟩ := hol_split g u hg ht
  have ee : v = holDag g P ⊤ (-(anti P ⊤ d)) + hol u.metric ⊤ (anti P ⊤ (-a)) := by
    rw [et,e,map_add,map_add,hz,zero_add,anti_holDag_swap g u.metric hg,anti_hol_swap u,
      map_neg,map_neg,map_neg]
  rw [ee,map_add,hol_twice,add_zero] at hd
  have he := coexact_zero g u.metric (hol_formal g u.metric) hd ⟨_,rfl⟩
  rw [he,zero_add] at ee
  refine ⟨-a,fun c h i ↦ Submodule.neg_mem _ (ha c h i),?_,ee⟩
  intro hp
  rw [ha' (hp.resolve_right hq),neg_zero]

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem double_implies {v : P.MixedForm ⊤} (he : DoubleExact u.metric v p q) :
    v ∈ LinearMap.range (u.metric.connection.D ⊤) ∧
    v ∈ LinearMap.range (hol u.metric ⊤) ∧ v ∈ LinearMap.range (anti P ⊤) := by
  obtain ⟨a,_,_,rfl⟩ := he
  refine ⟨⟨anti P ⊤ a,?_⟩,⟨_,rfl⟩,⟨-(hol u.metric ⊤ a),?_⟩⟩
  · rw [mixed_decomposition,LinearMap.add_apply,anti_twice,add_zero]
  · rw [map_neg,anti_hol_swap u,neg_neg]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
