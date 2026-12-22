module

public import ANNS.ChapterIII.FlatDoublePrimitive

/-! # ANNS III.2.125. The four equivalent exactness statements in Lemma III.2.125 -/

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


theorem lemma_2_125 (hg : g.Kahler) {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (hc : u.metric.connection.D ⊤ v = 0) :
    (v ∈ LinearMap.range (u.metric.connection.D ⊤) ↔ DoubleExact u.metric v p q) ∧
    (v ∈ LinearMap.range (hol u.metric ⊤) ↔ DoubleExact u.metric v p q) ∧
    (v ∈ LinearMap.range (anti P ⊤) ↔ DoubleExact u.metric v p q) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  have f := double_of_perp g u hg hv hc
  have e := perpendicular_of_exact g u hg (v := v)
  exact ⟨⟨fun a ↦ f (e (.inl a)),fun a ↦ (double_implies u a).1⟩,
    ⟨fun a ↦ f (e (.inr (.inl a))),fun a ↦ (double_implies u a).2.1⟩,
    ⟨fun a ↦ f (e (.inr (.inr a))),fun a ↦ (double_implies u a).2.2⟩⟩

theorem typed_potential (hg : g.Kahler) {v : P.MixedForm ⊤}
    (hv : P.ofDegree (p+1) (q+1) v.val)
    (he : v ∈ LinearMap.range (u.metric.connection.D ⊤)) :
    ∃ a : P.Form ⊤ p q, v =
      hol u.metric ⊤ (anti P ⊤ (P.asMixed ⊤ p q a)) := by
  obtain ⟨y,hy⟩ := he
  have hc : u.metric.connection.D ⊤ v = 0 := by rw [← hy,u.d_square]
  obtain ⟨a,ha,_,e⟩ := (lemma_2_125 g u hg hv hc).1.mp ⟨y,hy⟩
  exact ⟨⟨a.val,a.property,ha⟩,e⟩

theorem edge_exact_zero (hg : g.Kahler) {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (he : v ∈ LinearMap.range (u.metric.connection.D ⊤)) (h : p = 0 ∨ q = 0) : v = 0 := by
  obtain ⟨y,hy⟩ := he
  have hc : u.metric.connection.D ⊤ v = 0 := by rw [← hy,u.d_square]
  obtain ⟨a,_,ha,e⟩ := (lemma_2_125 g u hg hv hc).1.mp ⟨y,hy⟩
  rw [e,ha h,map_zero,map_zero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
