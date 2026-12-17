module

public import ANNS.ChapterIII.RealPullDifferential

/-! # ANNS III.2.25. Change of coordinates on a non-nested overlap -/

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

variable {P}

theorem realAt_overlap (v : P.RealForms U k) (a b : P.Display)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U) :
    realAt v a x = Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (realAt v b x) := by
  have he : realAt v (a.cut b.base) x = realAt v a x := by
    rw [realAt_coords v _ a (a.cut_le b.base) ⟨ha,hb⟩ hu]
    change Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) _ = _
    rw [a.coords_self ha,back_one]
  exact he.symm.trans (realAt_coords v (a.cut b.base) b (a.cut_in b.base) ⟨ha,hb⟩ hu)

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
