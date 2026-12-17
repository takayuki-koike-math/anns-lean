module

public import ANNS.ChapterIII.BundleActualAtlas
public import ANNS.ChapterIII.BundleOperator

/-! # ANNS III.2.11. The underlying vector bundle in mathlib on the given total space -/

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

attribute [local instance] linear

def changeL (i j : P.I) (x : X) : H r →L[ℂ] H r :=
  (P.e i).coordChangeL ℂ (P.e j) x

theorem changeL_apply {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v : H r) :
    P.changeL i j x v = P.read j x (P.write i x v) := by
  have h := Trivialization.apply_symm_apply_eq_coordChangeL (R := ℂ) (P.e i) (P.e j) ⟨hi,hj⟩ v
  rw [P.inverse_write hi] at h
  exact (congrArg Prod.snd h.symm).trans (P.read_apply hj _).symm

theorem changeL_good {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    A.Good (P.changeL i j) x := by
  have h : P.IsMap P (fun _ ↦ LinearMap.id) := identity P.total
  apply (P.operator_good P (P.compatible P h) hi hj).congr
  filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with y hy hy'
  exact ContinuousLinearMap.ext fun v ↦ (P.changeL_apply hy hy' v).symm

/-- Every fiber carries its subspace topology from the total space. -/
@[instance_reducible] def fiberTopology (V : X → Type) (r : ℕ) [TopologicalSpace (TotalSpace (H r) V)] :
    ∀ x, TopologicalSpace (V x) :=
  fun x ↦ TopologicalSpace.induced (@TotalSpace.mk X (H r) V x) inferInstance

@[instance_reducible] def fiberBundle :
    letI := fiberTopology V r
    FiberBundle (H r) V :=
  letI := fiberTopology V r
  { totalSpaceMk_isInducing' := fun _ ↦ ⟨rfl⟩
    trivializationAtlas' := Set.range P.e
    trivializationAt' := fun x ↦ P.e (P.cover x).choose
    mem_baseSet_trivializationAt' := fun x ↦ (P.cover x).choose_spec
    trivialization_mem_atlas' := fun x ↦ ⟨(P.cover x).choose,rfl⟩ }

theorem vectorBundle :
    letI := fiberTopology V r
    letI := P.fiberBundle
    VectorBundle ℂ (H r) V := by
  let := fiberTopology V r
  let := P.fiberBundle
  constructor
  case trivialization_linear' =>
    rintro _ ⟨i,rfl⟩
    exact P.linear i
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ x hx
    exact (P.changeL_good (i := i) (j := j) hx.1 hx.2).continuousAt.continuousWithinAt

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
