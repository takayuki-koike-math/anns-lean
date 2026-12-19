module

public import ANNS.ChapterIII.CurrentScaleAlgebra

/-! # ANNS III.2.114. Global scalar multiplication and its relation with the action of III.2.19 -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace SmoothOn

variable {f : X → ℂ} (hf : P.SmoothOn ⊤ f)
open Bidegree.WithFrame.Connection

def scaleCurrent (U : Opens X) (p q : ℕ) : Module.End ℂ (P.CurrentForm U p q) where
  toFun v := by
    refine ⟨fun a i ↦ currentField (a.val.scalarOn hf) (v.val a i),?_,?_⟩
    · intro a b ha hb h
      funext i
      change currentField (a.scalarOn hf) (v.val ⟨a,ha⟩ i) = _
      rw [v.change a b ha hb h,a.transformCurrent_scaled]
    exact fun a ha i ↦ currentField_type _ (v.degree a ha i)
  map_add' v w := CurrentForm.ext fun a h i ↦
    map_add (currentField (a.scalarOn hf)) (v.val ⟨a,h⟩ i) (w.val ⟨a,h⟩ i)
  map_smul' z v := CurrentForm.ext fun a h i ↦ map_smul (currentField (a.scalarOn hf)) z (v.val ⟨a,h⟩ i)

include hf in
theorem onOpen (U : Opens X) : P.SmoothOn U f :=
  fun a ↦ hf ⟨a.val,le_top⟩

theorem scale_form_apply (v : P.Form U p q) (a : P.Inside U) (i : Fin r) :
    ((hf.onOpen U).mul v).val a i = times (a.val.scalarOn hf) (v.val a i) :=
  wedge_scalar _ _

def scaleForm (U : Opens X) (p q : ℕ) : Module.End ℂ (P.Form U p q) where
  toFun := (hf.onOpen U).mul
  map_add' v w := by
    apply Form.ext
    intro a ha i
    simp only [Submodule.coe_add,Pi.add_apply,hf.scale_form_apply,map_add]
  map_smul' z v := by
    apply Form.ext
    intro a ha i
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,hf.scale_form_apply,map_smul,RingHom.id_apply]

theorem embedForm_scale (v : P.Form U p q) :
    P.embedForm U p q (hf.scaleForm U p q v) =
      hf.scaleCurrent U p q (P.embedForm U p q v) := by
  apply CurrentForm.ext
  intro a ha i
  rw [P.embedForm_apply]
  change asCurrent a.domain (((hf.onOpen U).mul v).val ⟨a,ha⟩ i) = _
  rw [hf.scale_form_apply,← asCurrent_times]
  rfl

end SmoothOn

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
