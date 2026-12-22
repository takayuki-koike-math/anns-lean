module

public import ANNS.ChapterIII.SerreTestComplexes

/-! # ANNS III.2.132. The LF topology stabilizes on a compact manifold -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace FormTopology.Cover
open Dolbeault DolbeaultQuotient
variable (C : Cover P) (p q : ℕ)

variable [CompactSpace X] [T2Space X] (L : CompactExhaustion X)

theorem stage_all : ∃ j, ∀ v : C.Global p q, v ∈ C.Stage p q L j := by
  obtain ⟨j,hj⟩ := L.exists_superset_of_isCompact isCompact_univ
  refine ⟨j,fun v ↦ (C.fixed_iff p q (stageSet L j) v).mpr ?_⟩
  intro _ x _ hx
  exact (hx (hj (mem_univ x))).elim

def compactTests : C.LF p q L ≃L[ℂ] C.Global p q := by
  let j := (C.stage_all p q L).choose
  have hj : ∀ v : C.Global p q, v ∈ C.Stage p q L j := (C.stage_all p q L).choose_spec
  let e : C.Global p q →L[ℂ] C.Stage p q L j :=
    (ContinuousLinearMap.id ℂ _).codRestrict _ hj
  exact
    { toLinearEquiv :=
        { toLinearMap := (C.into p q L).toLinearMap
          invFun := (C.insertStage p q L j) ∘ e
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      continuous_toFun := (C.into p q L).continuous
      continuous_invFun := (C.insertStage p q L j).continuous.comp e.continuous }

theorem lf_first : FirstCountableTopology (C.LF p q L) :=
  (C.compactTests p q L).toHomeomorph.isInducing.firstCountableTopology

end FormTopology.Cover

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
