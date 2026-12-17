module

public import ANNS.ChapterIII.FormEvaluation

/-! # ANNS III.2.17. Change of arbitrary frames and coordinates at every point of an overlap. -/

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

namespace Form

variable {P} (v w : P.Form U p q) (a b : P.Display)

theorem point_change (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U) (i : Fin r) :
    point v a x i = ∑ j, a.coefficient b i j x •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (point v b x j) := by
  let e := (a.cut b.base).cut U
  have hs : e.base ≤ (b.cut U).base := inf_le_inf (a.cut_in b.base) le_rfl
  have hm : x ∈ e.base := ⟨⟨ha,hb⟩,hu⟩
  rw [← point_cut v a b.base ha hb hu]
  unfold point
  rw [change v e (b.cut U) _ _ hs,Display.at_transform _ _ _ _ _ hm]
  rfl

theorem point_dbar (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U) (i : Fin r) :
    point (P.dbar U p q v) a x i = ∑ j, a.coefficient b i j x •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (point (P.dbar U p q v) b x j) :=
  point_change _ a b ha hb hu i

theorem point_column (i : Fin r) {z : H a.dim} (hz : z ∈ (a.cut U).domain) :
    point v a (a.e.symm z) i =
      Bidegree.evaluate (a.cut U).domain z (v.val ⟨a.cut U,a.cut_in U⟩ i) := by
  change Bidegree.evaluate (a.cut U).domain (a.e (a.e.symm z)) _ = _
  rw [a.e.right_inv hz.1]

theorem point_zero (x : X) (i : Fin r) : point (0 : P.Form U p q) a x i = 0 :=
  map_zero (Bidegree.evaluate (a.cut U).domain (a.e x))

theorem point_add (x : X) (i : Fin r) : point (v+w) a x i = point v a x i + point w a x i :=
  map_add (Bidegree.evaluate (a.cut U).domain (a.e x))
    (v.val ⟨a.cut U,a.cut_in U⟩ i) (w.val ⟨a.cut U,a.cut_in U⟩ i)

theorem point_smul (x : X) (i : Fin r) (s : ℂ) : point (s • v) a x i = s • point v a x i :=
  map_smul (Bidegree.evaluate (a.cut U).domain (a.e x)) s (v.val ⟨a.cut U,a.cut_in U⟩ i)

end Form

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
