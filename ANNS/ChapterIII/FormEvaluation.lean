module

public import ANNS.ChapterIII.BundleDolbeault
public import ANNS.ChapterIII.LocalFormSmooth

/-! # ANNS III.2.17. Values in any chart and frame, and their restriction to overlaps. -/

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

def point (x : X) (i : Fin r) : Bidegree.Alg a.dim :=
  (a.cut U).atPoint x (v.val ⟨a.cut U,a.cut_in U⟩) i

theorem point_eq (ha : a.base ≤ U) (hx : x ∈ a.base) (i : Fin r) :
    point v a x i = a.atPoint x (v.val ⟨a,ha⟩) i := by
  rw [point,change v (a.cut U) a _ ha (a.cut_le U)]
  exact a.at_cut U ⟨hx,ha hx⟩ _ i

theorem point_cut (T : Opens X) (hx : x ∈ a.base) (ht : x ∈ T) (hu : x ∈ U) (i : Fin r) :
    point v (a.cut T) x i = point v a x i := by
  let small := (a.cut T).cut U
  have hs : small.base ≤ (a.cut U).base := inf_le_inf (a.cut_le T) le_rfl
  have hm : x ∈ small.base := ⟨⟨hx,ht⟩,hu⟩
  unfold point
  rw [change v small (a.cut U) _ _ hs,Display.at_transform _ _ _ _ _ hm]
  change (∑ j, a.coefficient a i j x • Bidegree.back (Jacobian.hol (a.coords a) (a.e x))
    ((a.cut U).atPoint x (v.val ⟨a.cut U,a.cut_in U⟩) j)) = _
  simp only [Display.coefficient,a.frame.read_write (a.valid hx),a.coords_self hx,back_one]
  simp [Pi.single_apply]

theorem point_restrict (k : T ≤ U) (hx : x ∈ a.base) (ht : x ∈ T) (i : Fin r) :
    point (P.restrictForm p q k v) a x i = point v a x i := by
  rw [← point_cut v a T hx ht (k ht),point_eq v _ ((a.cut_in T).trans k) ⟨hx,ht⟩]
  rfl

theorem point_degree (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    ofType p q (point v a x i) :=
  evaluate_type (degree v (a.cut U) (a.cut_in U) i) ((a.cut U).to_domain ⟨hx,hu⟩)

theorem point_ext {v w : P.Form U p q}
    (h : ∀ (a : P.Display) (x : X), x ∈ a.base → x ∈ U →
      ∀ i, point v a x i = point w a x i) : v = w := by
  apply Subtype.ext
  funext a
  apply a.val.ext
  intro x hx i
  rw [← point_eq v a.val a.property hx,← point_eq w a.val a.property hx]
  exact h a.val x hx (a.property hx) i

end Form

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
