module

public import ANNS.ChapterIII.FormSections
public import ANNS.ChapterIII.FormTransition

/-! # ANNS III.2.17. Formula (145) and the global Dolbeault differential, without a metric. -/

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

def dbar (U : Opens X) (p q : ℕ) : P.Form U p q →ₗ[ℂ] P.Form U p (q+1) where
  toFun v := by
    refine ⟨fun a ↦ component a.val.domain r .anti (v.val a),?_,?_⟩
    · intro a b ha hb h
      change component a.domain r .anti (v.val ⟨a,ha⟩) =
        a.transform b h (component b.domain r .anti (v.val ⟨b,hb⟩))
      rw [Form.change v a b ha hb h,a.transform_anti]
    exact fun a ha i ↦ anti_shift _ (Form.degree v a ha i)
  map_add' v w := Form.ext fun a h i ↦
    map_add (onForms a.domain .anti) (v.val ⟨a,h⟩ i) (w.val ⟨a,h⟩ i)
  map_smul' z v := Form.ext fun a h i ↦ map_smul (onForms a.domain .anti) z (v.val ⟨a,h⟩ i)

theorem formula_145 (v : P.Form U p q) (a : P.Display) (h : a.base ≤ U) (i : Fin r) :
    (P.dbar U p q v).val ⟨a,h⟩ i = onForms a.domain .anti (v.val ⟨a,h⟩ i) := rfl

theorem dbar_change (v : P.Form U p q) (a b : P.Display) (ha : a.base ≤ U)
    (hb : b.base ≤ U) (h : a.base ≤ b.base) :
    component a.domain r .anti (v.val ⟨a,ha⟩) =
      a.transform b h (component b.domain r .anti (v.val ⟨b,hb⟩)) :=
  Form.change (P.dbar U p q v) a b ha hb h

theorem dbar_restrict (h : T ≤ U) (v : P.Form U p q) :
    P.restrictForm p (q+1) h (P.dbar U p q v) =
      P.dbar T p q (P.restrictForm p q h v) := rfl

theorem dbar_square (v : P.Form U p q) :
    P.dbar U p (q+1) (P.dbar U p q v) = 0 :=
  Form.ext fun a ha i ↦ (mini_exercise_1_10 a.domain .anti).1 (v.val ⟨a,ha⟩ i)

theorem mini_exercise_2_17_i (U : Opens X) (p q : ℕ) :
    ∃! D : P.Form U p q →ₗ[ℂ] P.Form U p (q+1),
      (∀ (v : P.Form U p q) (a : P.Display) (h : a.base ≤ U) (i : Fin r),
        (D v).val ⟨a,h⟩ i = onForms a.domain .anti (v.val ⟨a,h⟩ i)) ∧
      (P.dbar U p (q+1)).comp D = 0 := by
  refine ⟨P.dbar U p q,⟨P.formula_145,LinearMap.ext fun v ↦ P.dbar_square v⟩,?_⟩
  exact fun _ h ↦ LinearMap.ext fun v ↦ Form.ext fun a ha i ↦ h.1 v a ha i

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
