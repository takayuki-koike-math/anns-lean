module

public import ANNS.ChapterII.SingularEdgeSpaces
public import ANNS.ChapterII.GoodOpenAcyclic

/-! # ANNS II.3.81. Local acyclicity on opens and Leray for good covers without triangulations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}


theorem open_lc (hX : LocallyContractibleSpace X) (D : Opens X) :
    LocallyContractibleSpace (TopCat.of (D : Set X)) := by
  change LocallyContractibleSpace D
  intro x S hx
  let T := Subtype.val '' S
  have hT (y : T) : ∃ a ∈ S, a.val = y.val := y.property
  let k : C(T,S) := ⟨fun y ↦ ⟨⟨y.val,by
    obtain ⟨a,_,e⟩ := hT y
    exact e ▸ a.property⟩,by
    obtain ⟨a,ha,e⟩ := hT y
    convert ha using 1
    exact Subtype.ext e.symm⟩,
    by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtypeVal⟩
  obtain ⟨A,hA,hm,z,hh⟩ := hX x.val T (D.isOpen.isOpenMap_subtypeVal.image_mem_nhds hx)
  let B : Set D := Subtype.val ⁻¹' A
  have hB : B ⊆ S := by
    intro y hy
    obtain ⟨a,ha,e⟩ := hA hy
    exact (show a = y from Subtype.ext e) ▸ ha
  let j : C(B,A) := ⟨fun u ↦ ⟨u.val.val,u.property⟩,
    by apply Continuous.subtype_mk; exact continuous_subtypeVal.comp continuous_subtypeVal⟩
  exact ⟨B,hB,continuous_subtypeVal.continuousAt hm,k z,
    (ContinuousMap.Homotopic.refl k).comp (hh.comp (.refl j))⟩

theorem open_positive [T2Space X] (hX : LocallyContractibleSpace X) (D : Opens X)
    [ParacompactSpace (TopCat.of (D : Set X))]
    [ContractibleSpace (TopCat.of (D : Set X))]
    (G : Type u) [AddCommGroup G] (hn : n ≠ 0) :
    Subsingleton (Sheaf.H'.{u} (GX X G) n D) := by
  have := contractible_positive (open_lc hX D) G hn
  exact (openCohomology D G n).injective.subsingleton

theorem leray [MetrizableSpace X] (hX : LocallyContractibleSpace X)
    (hu : iSup U = ⊤) (h : Good U) (G : Type u) [AddCommGroup G] :
    Leray (GX X G) U := by
  refine ⟨hu,?_⟩
  intro q t ht n hn
  have := h.contractible_meet q t ht
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact open_positive hX (meet U t) G hn.ne'

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
