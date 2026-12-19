module

public import ANNS.ChapterIII.StarHodgeTransfer

/-! # ANNS III.2.125. The splitting for the (1,0) part from the star and the existing Dolbeault theorem -/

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


theorem hol_split (hg : g.Kahler) {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val) :
    ∃ z a d : P.MixedForm ⊤,
      anti P ⊤ z = 0 ∧ P.ofDegree (p-1) q a.val ∧ (p = 0 → a = 0) ∧
      v = z + holDag g P ⊤ d + hol u.metric ⊤ a := by
  by_cases large : n < p ∨ n < q
  · refine ⟨0,0,0,map_zero _,fun _ _ _ ↦ Submodule.zero_mem _,fun _ ↦ rfl,?_⟩
    rw [degree_vanish b hv large,map_zero,map_zero,zero_add,zero_add]
  obtain ⟨z,c,d,hz,hz',hc,_,hd,e⟩ := mixed_split g u.metric (star_type g hv)
  obtain ⟨w,hw⟩ := unstar_exact g hc
  refine ⟨unstarE g P ⊤ z,starE g P ⊤ d,w,unstar_closed g u hg hz hz',?_,?_,?_⟩
  · have he := star_type g hd
    rwa [show n-(n-p+1) = p-1 by omega,show n-(n-q) = q by omega] at he
  · intro he
    rw [degree_vanish b hd (Or.inr (by omega)),map_zero]
  · have H := congrArg (unstarE g P ⊤) e
    rwa [inverse_left,map_add,map_add,← hw,unstar_coexact] at H

omit [T2Space X] [CompactSpace X] in
theorem anti_hol_swap (v : P.MixedForm U) :
    anti P U (hol u.metric U v) = -hol u.metric U (anti P U v) := by
  have e := DFunLike.congr_fun (hol_anti u U) v
  exact eq_neg_of_add_eq_zero_right e

omit [T2Space X] [CompactSpace X] in
include h in
theorem anti_holDag_swap (hg : g.Kahler) (v : P.MixedForm U) :
    anti P U (holDag g P U v) = -holDag g P U (anti P U v) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (anti_holDag g h hg U) v)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
