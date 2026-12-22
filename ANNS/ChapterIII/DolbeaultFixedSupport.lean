module

public import ANNS.ChapterIII.DolbeaultChangeCover

/-! # ANNS III.2.115. Closed subspaces of sections with prescribed compact support -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

variable [T2Space X] (L M : Compacts X)

def outside : Opens X := ⟨(L : Set X)ᶜ,L.isCompact.isClosed.isOpen_compl⟩

def fixed : Submodule ℂ (C.Global p q) :=
  LinearMap.ker ((P.restrictForm p q (show outside L ≤ ⊤ from le_top)).comp
    (C.readForm p q).toLinearMap)

theorem fixed_iff (v : C.Global p q) :
    v ∈ C.fixed p q L ↔ ∀ a : P.Display,∀ x ∈ a.base,x ∉ (L : Set X) →
      ∀ i,Form.point (C.readForm p q v) a x i = 0 := by
  change P.restrictForm p q (show outside L ≤ ⊤ from le_top) (C.readForm p q v) = 0 ↔ _
  constructor
  · intro h a x ha hx i
    rw [← Form.point_restrict _ _ (T := outside L) le_top ha hx,h,Form.point_zero]
  · intro h
    apply Form.point_ext
    intro a x ha hx i
    rw [Form.point_restrict _ _ _ ha hx,Form.point_zero]
    exact h a x ha hx i

theorem fixed_closed : IsClosed (C.fixed p q L : Set (C.Global p q)) := by
  change IsClosed {v | v ∈ C.fixed p q L}
  simp_rw [fixed_iff,ofPred_forall]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_iInter fun ha ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦ ?_
  exact closed_eq _ _ (C.point_continuous p q a ha i) (fun _ ↦ continuous_const)

theorem fixed_mono (h : (L : Set X) ⊆ M) : C.fixed p q L ≤ C.fixed p q M := by
  intro v hv
  exact (C.fixed_iff p q M v).mpr fun a x ha hx i ↦
    (C.fixed_iff p q L v).mp hv a x ha (fun hh ↦ hx (h hh)) i

instance : CompleteSpace (C.fixed p q L) :=
  (C.fixed_closed p q L).isComplete.completeSpace_coe

instance : IsUniformAddGroup (C.fixed p q L) := (C.fixed p q L).toAddSubgroup.isUniformAddGroup
instance : FirstCountableTopology (C.fixed p q L) :=
  IsInducing.firstCountableTopology (f := (C.fixed p q L).subtype) .subtypeVal
instance : LocallyConvexSpace ℝ (C.fixed p q L) :=
  .induced ((C.fixed p q L).subtype.restrictScalars ℝ)

theorem fixed_frechet : CompleteSpace (C.fixed p q L) ∧ FirstCountableTopology (C.fixed p q L) ∧
    T2Space (C.fixed p q L) ∧ LocallyConvexSpace ℝ (C.fixed p q L) :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
