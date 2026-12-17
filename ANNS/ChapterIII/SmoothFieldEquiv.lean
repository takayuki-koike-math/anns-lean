module

public import ANNS.ChapterIII.SmoothFieldSections

/-! # ANNS III.2.19. Recovery of a section in the original fibers, without a closedness hypothesis. -/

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

theorem smooth_of_represents {f : ∀ y : U, V y.val} {v : P.Form U 0 0}
    (h : P.Represents f v) : P.IsSmoothSection U f := by
  intro a
  obtain ⟨u,e,_⟩ := P.section_column v a
  refine ⟨u,fun x hx i ↦ ?_⟩
  have he := h a.val x hx (a.property hx) i
  rw [Form.point_eq _ a.val a.property hx i,← e] at he
  change Bidegree.evaluate a.val.domain _ (scalar a.val.domain (u i)) = _ at he
  rw [scalar_eval] at he
  exact (Function.LeftInverse.injective (constant_unit a.val.dim)) he

theorem form_to_smooth (v : P.Form U 0 0) : ∃! f : P.SmoothSection U, P.Represents f.val v := by
  have aux (y : U) : ∃ w : V y.val, ∀ a : P.Display, y.val ∈ a.base →
      ∀ i, Form.point v a y.val i = unitForm a.dim (a.frame.read y.val w i) := by
    obtain ⟨b,hb⟩ := P.displays_cover y.val
    obtain ⟨w,hw⟩ := P.functionEncoding.full b trivial _ hb (Form.point v b y.val)
      (Form.point_degree v b hb y.property)
    refine ⟨w,fun a ha i ↦ ?_⟩
    rw [Form.point_change v a b ha hb y.property i,← hw]
    exact (P.functionEncoding.transform a b _ ha hb w i).symm
  choose f hf using aux
  have hr : P.Represents f v := fun a x ha hu i ↦ hf ⟨x,hu⟩ a ha i
  refine ⟨⟨f,P.smooth_of_represents hr⟩,hr,fun g hg ↦ Subtype.ext ?_⟩
  funext y
  obtain ⟨a,ha⟩ := P.displays_cover y.val
  apply P.functionEncoding.injective a trivial _ ha
  exact funext fun i ↦ (hg a y.val ha y.property i).symm.trans (hf y a ha i)

def smoothEquiv (U : Opens X) : P.SmoothSection U ≃ P.Form U 0 0 where
  toFun s := (P.smooth_to_form s).choose
  invFun v := (P.form_to_smooth v).choose
  left_inv s := ((P.form_to_smooth _).choose_spec.2 s (P.smooth_to_form s).choose_spec.1).symm
  right_inv v := ((P.smooth_to_form _).choose_spec.2 v (P.form_to_smooth v).choose_spec.1).symm

theorem smoothEquiv_eval (s : P.SmoothSection U) :
    P.Represents s.val (P.smoothEquiv U s) := (P.smooth_to_form s).choose_spec.1

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
