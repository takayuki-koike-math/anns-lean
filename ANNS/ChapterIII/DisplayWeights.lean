module

public import ANNS.ChapterIII.SmoothDisplayWeight
public import ANNS.ChapterIII.OkaManifoldAtlas

/-! # ANNS III.2.20. A smooth, locally finite family subordinate to displays -/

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

structure Weights where
  w : P.Display → X → ℝ
  nonneg : ∀ a x, 0 ≤ w a x
  pos : ∀ x, ∃ a, 0 < w a x
  sub : ∀ a, tsupport (w a) ⊆ a.base
  lf : LocallyFinite (fun a ↦ support (w a))
  smooth : ∀ a (b : P.Display), ContDiffOn ℝ ∞ (w a ∘ b.e.symm) b.domain

theorem weights [T2Space X] [ParacompactSpace X] : Nonempty P.Weights := by
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : P.Display ↦ (a.base : Set X)) (fun a ↦ a.base.isOpen)
    (fun x _ ↦ mem_iUnion.mpr (P.displays_cover x))
  choose w hw he hd using fun a : P.Display ↦
    a.smooth_weight ((f a).continuous.isOpen_support) (hf a)
  refine ⟨w,hw,?_,?_,?_,hd⟩
  · intro x
    obtain ⟨a,ha⟩ := f.exists_pos (mem_univ x)
    exact ⟨a,lt_of_le_of_ne (hw a x) (Ne.symm
      (show x ∈ support (w a) by rw [he]; exact ha.ne'))⟩
  · intro a
    rw [tsupport,he]
    exact hf a
  · simp only [he]
    exact f.locallyFinite

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
