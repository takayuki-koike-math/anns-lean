module

public import ANNS.ChapterIII.RealPointValues

/-! # ANNS III.2.22. Local degree, reality and the scalar cocycle -/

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

variable {P} (v : P.RealForms U k) (a b : P.Display)

theorem realAt_pure (hx : x ∈ a.base) (hu : x ∈ U) :
    PureDegree k (realAt v a x) :=
  pure_of_total (v.property.2 ⟨a.cut U,a.cut_in _⟩).1 ((a.cut U).to_domain ⟨hx,hu⟩)

theorem realAt_bar (x : X) : barAlg a.dim (realAt v a x) = realAt v a x := by
  let c : P.Inside U := ⟨a.cut U,a.cut_in U⟩
  exact (evaluate_bar (a.e x) (v.val c)).symm.trans
    (congrArg (evaluate c.val.domain (a.e x)) (v.property.2 c).2)

theorem realAt_coords (e : a.base ≤ b.base) (hx : x ∈ a.base) (hu : x ∈ U) :
    realAt v a x = Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (realAt v b x) := by
  have g : (a.cut U).base ≤ (b.cut U).base := inf_le_inf e le_rfl
  have h := realAt_change v _ _ g (a.cut_in U) (b.cut_in U) (x := x) ⟨hx,hu⟩
  rw [real_read v _ (a.cut_in U) ⟨hx,hu⟩,real_read v _ (b.cut_in U) ⟨e hx,hu⟩] at h
  exact h

theorem realAt_coord_eq {z : H a.dim} (hz : z ∈ (a.cut U).domain) :
    realAt v a (a.e.symm z) =
      evaluate (a.cut U).domain z (v.val ⟨a.cut U,a.cut_in _⟩) := by
  rw [realAt,a.e.right_inv hz.1]

theorem real_at_linear (a : P.Display) (x : X) (u v : P.RealForms U k) (c : ℝ) :
    realAt (c • u + v) a x = c • realAt u a x + realAt v a x := by
  exact (map_add (evaluate (a.cut U).domain (a.e x)) _ _).trans
    (congrArg (· + _) ((evaluate (a.cut U).domain (a.e x)).map_smul_of_tower c _))

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
