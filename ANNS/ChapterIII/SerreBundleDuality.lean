module

public import ANNS.ChapterIII.DualLocalFrame
public import ANNS.ChapterIII.FrameMatrix
public import ANNS.ChapterIII.FormOverlap

/-! # ANNS III.2.121. Holomorphic bundles paired by evaluation and the transposed pairing -/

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

/-- Local descriptions of a perfect bilinear bundle pairing by dual frames. -/
structure Partners (P : Presentation A V r) (Q : Presentation A W r) where
  pair : ∀ x, W x →ₗ[ℂ] Module.Dual ℂ (V x)
  local_pair : ∀ x, ∃ i : P.I, ∃ j : Q.I, x ∈ P.U i ∧ x ∈ Q.U j ∧
    ∀ y ∈ P.U i, y ∈ Q.U j → ∀ (w : W y) (v : V y),
      Q.read j y w ⬝ᵥ P.read i y v = pair y w v

namespace Partners
variable (B : Partners P Q)

def evaluation (P : Presentation A V r) : Partners P (Dual.bundle P).data where
  pair _ := LinearMap.id
  local_pair x := by
    obtain ⟨i,hi⟩ := P.cover x
    exact ⟨i,i,hi,hi,fun _ hy _ ↦ Dual.pairing P (i := i) hy⟩

def flip : Partners Q P where
  pair x := (B.pair x).flip
  local_pair x := by
    obtain ⟨i,j,hi,hj,e⟩ := B.local_pair x
    exact ⟨j,i,hj,hi,fun y hj' hi' v w ↦ (dotProduct_comm _ _).trans (e y hi' hj' w v)⟩

theorem bijective (x : X) : Function.Bijective (B.pair x) := by
  obtain ⟨i,j,hi,hj,e⟩ := B.local_pair x
  constructor
  · intro w z hw
    have h : Q.read j x w = Q.read j x z := by
      funext k
      have hv := (e x hi hj w (P.write i x (Pi.single k 1))).trans
        ((congrArg (fun a : Module.Dual ℂ (V x) ↦ a (P.write i x (Pi.single k 1))) hw).trans
          (e x hi hj z _).symm)
      simpa [P.read_write hi] using hv
    rw [← Q.write_read hj w,h,Q.write_read hj]
  · intro f
    let F := (f.comp (P.write i x)).toContinuousLinearMap
    refine ⟨Q.write j x (Dual.pack r F),?_⟩
    apply LinearMap.ext
    intro v
    rw [← e x hi hj,Q.read_write hj,Dual.pack_apply]
    exact congrArg f (P.write_read hi v)

def pairing (x : X) : W x ≃ₗ[ℂ] Module.Dual ℂ (V x) :=
  LinearEquiv.ofBijective _ (B.bijective x)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
