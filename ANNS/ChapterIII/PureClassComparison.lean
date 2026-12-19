module

public import ANNS.ChapterIII.HodgeCycleSplit

/-! # ANNS III.2.126. Equal Dolbeault classes with flat-closed representatives give equal total classes -/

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


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open Dolbeault
abbrev DCycles (P : Presentation A V r) (p q : ℕ) :=
  ANNS.NonnegativeCohomology.cycles (P.dbar ⊤ p) q

abbrev dolClass (P : Presentation A V r) (p q : ℕ) :=
  ANNS.NonnegativeCohomology.classOf (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) q

theorem range_of_eq {v y : DCycles P p q} (e : dolClass P p q v = dolClass P p q y) :
    P.asMixed ⊤ p q v.val - P.asMixed ⊤ p q y.val ∈ LinearMap.range (anti P ⊤) := by
  have h := (Submodule.Quotient.eq (ANNS.NonnegativeCohomology.boundaries
    (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) q)).mp e
  rw [← map_sub]
  cases q with
  | zero =>
    have he : v-y=0 := (Submodule.mem_bot ℂ).mp h
    have hs : v.val-y.val=0 := congrArg Subtype.val he
    rw [hs,map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨a,ha⟩ := h
    exact ⟨P.asMixed ⊤ p q a,congrArg (P.asMixed ⊤ p (q+1)) (congrArg Subtype.val ha)⟩

theorem double_boundary {v : P.MixedForm ⊤} (he : DoubleExact u.metric v p q)
    (e : p+q = k) : v ∈ boundaries u k := by
  obtain ⟨a,ha,ha',rfl⟩ := he
  refine ⟨anti P ⊤ a,?_,?_⟩
  · by_cases hq : q = 0
    · rw [ha' (Or.inr hq),map_zero]
      exact Submodule.zero_mem _
    apply source_type' (p := p) (q := q) _ e
    · intro hp
      rw [ha' (Or.inl hp),map_zero]
    have ht := anti_type ha
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)] at ht
  · rw [mixed_decomposition,LinearMap.add_apply,anti_twice,add_zero]

variable [T2Space X] [CompactSpace X]

theorem pure_difference (hg : g.Kahler) {v y : DCycles P p q}
    (e : dolClass P p q v = dolClass P p q y)
    (hv : u.metric.connection.D ⊤ (P.asMixed ⊤ p q v.val) = 0)
    (hy : u.metric.connection.D ⊤ (P.asMixed ⊤ p q y.val) = 0)
    (hk : p+q = k) :
    P.asMixed ⊤ p q v.val - P.asMixed ⊤ p q y.val ∈ boundaries u k := by
  let z := P.asMixed ⊤ p q v.val - P.asMixed ⊤ p q y.val
  have ht : P.ofDegree p q z.val := fun c h i ↦
    Submodule.sub_mem _ (v.val.property.2 c h i) (y.val.property.2 c h i)
  have hc : u.metric.connection.D ⊤ z = 0 := by dsimp only [z]; rw [map_sub,hv,hy,sub_self]
  exact double_boundary u ((lemma_2_125 g u hg ht hc).2.2.mp (range_of_eq e)) hk

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
