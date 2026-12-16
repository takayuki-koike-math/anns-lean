module

public import ANNS.ChapterII.SingularOneImage
public import ANNS.ChapterII.SingularOneRestriction
public import ANNS.ChapterI.MonoSimple

/-! # ANNS II.3.81, II.3.85. Degree one without separation or paracompactness. Simple or nullhomotopic neighborhoods suffice. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


theorem simple_zero [SimplyConnectedSpace X] (z : SingularCohomology X G 1) : z = 0 := by
  apply of_loops_zero
  intro x p
  obtain ⟨a,rfl⟩ := representative z
  have h := congrArg (reduced a)
    (Hurewicz.edge_homotopic (SimplyConnectedSpace.paths_homotopic (p.trans p) p))
  rw [Hurewicz.edge_trans,map_add] at h
  rw [loopValue_class,← reduced_path]
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem locallyZero_of_simple (h : CousinData.Flat.SimpleNeighborhoods X)
    (z : SingularCohomology X G 1) : LocallyZero z := by
  intro x
  obtain ⟨s,hs,hx,ha⟩ := h x
  let V : Opens X := ⟨s,hs⟩
  have : SimplyConnectedSpace (TopCat.of (V : Set X)) := ha
  exact ⟨V,hx,(vanishing_iff V z).mpr (simple_zero _)⟩

theorem locallyZero_of_lc (h : LocallyContractibleSpace X) (z : SingularCohomology X G 1) :
    LocallyZero z := by
  intro x
  obtain ⟨A,ha,hm,ht⟩ := h x Set.univ Filter.univ_mem
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hm
  have e := (ht.comp_left (ContinuousMap.inclusion hV)).comp_right
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥(Set.univ : Set X),X))
  exact ⟨⟨V,ho⟩,hx,null_vanishing ⟨V,ho⟩ e z⟩

theorem global_bijective_of_simple [LocallyPathConnectedSpace X]
    (h : CousinData.Flat.SimpleNeighborhoods X) (G : Type u) [AddCommGroup G] :
    Function.Bijective (SingularEdge.comparison X G 1) :=
  ⟨global_injective G,fun z ↦ (global_image z).mpr (locallyZero_of_simple h z)⟩

theorem global_bijective_of_lc (h : LocallyContractibleSpace X) (G : Type u) [AddCommGroup G] :
    Function.Bijective (SingularEdge.comparison X G 1) :=
  let := SingularEdge.locally_path_connected h
  ⟨global_injective G,fun z ↦ (global_image z).mpr (locallyZero_of_lc h z)⟩

theorem cover_bijective [LocallyPathConnectedSpace X] (hu : iSup U = ⊤)
    (h : Trivializing U) (G : Type u) [AddCommGroup G] :
    Function.Bijective (SingularEdge.toSingular hu G 1) := by
  refine ⟨cover_injective hu G,fun z ↦ (cover_image hu z).mpr fun i ↦ ?_⟩
  intro x p hp
  exact null_vanishing (U i) (h i ⟨x,hp ⟨0,p.source⟩⟩) z p hp

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
