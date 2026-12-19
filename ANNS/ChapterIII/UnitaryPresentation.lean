module

public import ANNS.ChapterIII.UnitaryFlatDual
public import ANNS.ChapterIII.BundleActualAtlas
public import ANNS.ChapterIII.BundleRecovery
public import ANNS.ChapterIII.ReductionRegularSet
public import ANNS.ChapterIII.DisplayEuclidean

/-! # ANNS III.2.123. Unitary flatness in the chosen holomorphic frames -/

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

abbrev overlap (i j : P.I) := P.U i ⊓ P.U j

def IsUnitaryFlat : Prop :=
  ∀ i j : P.I, IsLocallyConstant (fun y : P.overlap i j ↦ (P.transition i j y.val).val) ∧
    ∀ y : P.overlap i j, (P.transition i j y.val).val ∈ unitaryGroup (Fin r) ℂ

theorem transition_value (i j : P.I) (y : P.overlap i j) :
    Flat.value (X := A.object) (P.frames.transition.matrix i j) y =
      (P.transition i j y.val).val := by
  unfold transition
  rw [GeometricDescent.evaluateOn_mem _ y.property]
  apply Matrix.ext
  intro k l
  exact Atlas.value (A := A) (W := P.overlap i j) _ y

theorem IsUnitaryFlat.unitary {P : Presentation A V r} (u : P.IsUnitaryFlat)
    {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    (P.transition i j x).val ∈ unitaryGroup (Fin r) ℂ :=
  (u i j).2 ⟨x,hi,hj⟩

theorem unitary_of_compatible (h : Flat.Compatible A.object P.frames) : P.IsUnitaryFlat := by
  intro i j
  simp only [← P.transition_value i j]
  exact ⟨Flat.locally_constant (h i j),Flat.value_unitary (h i j)⟩

theorem unitary_iff [T2Space X] [SecondCountableTopology X] :
    P.IsUnitaryFlat ↔ Flat.Compatible A.object P.frames := by
  refine ⟨fun h i j ↦ ?_,P.unitary_of_compatible⟩
  apply (Flat.reduced_iff (example_2_31_i A.manifold) (Components.manifold_reduced A.manifold)).mpr
  have he : Flat.value (X := A.object) (P.frames.transition.matrix i j) =
      fun y : P.overlap i j ↦ (P.transition i j y.val).val :=
    funext (P.transition_value i j)
  rw [he]
  exact h i j

theorem IsUnitaryFlat.sheaf {P : Presentation A V r} [T2Space X] [SecondCountableTopology X]
    (h : P.IsUnitaryFlat) (e : 0 < r) : Flat.definition_2_123 A.object P.sheaf r :=
  ⟨e,P.frames,P.unitary_iff.mp h⟩

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
