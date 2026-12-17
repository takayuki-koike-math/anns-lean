module

public import ANNS.ChapterIII.SmoothMetricExists
public import ANNS.ChapterIII.RealFunctionForms
public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # ANNS III.2.22. Refining arbitrary open covers by locally finite smooth supports -/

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

variable {X Y : TopCat.{0}}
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

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {ι : Type} (Q : ι → Opens X)

abbrev refinement (j : ι × P.Display) : Opens X := Q j.1 ⊓ j.2.base

structure Cutoffs where
  ref : PartitionOfUnity (ι × P.Display) X univ
  sub : ref.IsSubordinate (fun j ↦ (P.refinement Q j : Set X))
  w : (ι × P.Display) → X → ℝ
  nonneg : ∀ j x, 0 ≤ w j x
  supp : ∀ j, support (w j) = support (ref j)
  smooth : ∀ j (a : P.Display), ContDiffOn ℝ ∞ (w j ∘ a.e.symm) a.domain

theorem cutoffs [T2Space X] [ParacompactSpace X] (hQ : iSup Q = ⊤) :
    Nonempty (P.Cutoffs Q) := by
  have h : univ ⊆ ⋃ j, (P.refinement Q j : Set X) := by
    intro x _
    obtain ⟨a,ha⟩ := P.displays_cover x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup Q by rw [hQ]; trivial)
    exact mem_iUnion.mpr ⟨(i,a),hi,ha⟩
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    _ (fun j ↦ (P.refinement Q j).isOpen) h
  choose w hw he hd using fun j : ι × P.Display ↦ j.2.smooth_weight
    (f j).continuous.isOpen_support (fun _ hx ↦ (hf j hx).2)
  exact ⟨f,hf,w,hw,he,hd⟩


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
