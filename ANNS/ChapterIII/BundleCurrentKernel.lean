module

public import ANNS.ChapterIII.BundleFormCurrentMap
public import ANNS.ChapterIII.CurrentHorizontalKernel

/-! # ANNS III.2.114. The degree zero kernel for a general vector bundle -/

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

variable (P)

/-- The inclusion identifies the degree zero kernels, on every open subset. -/
theorem current_kernel_zero (S : P.CurrentForm U p 0) (h : P.currentDbar U p 0 S = 0) :
    ∃! v : P.Form U p 0,P.dbar U p 0 v = 0 ∧ P.embedForm U p 0 v = S := by
  have hz (a : P.Inside U) (i : Fin r) : onCurrents a.val.domain .anti (S.val a i) = 0 :=
    congrArg (fun w : P.CurrentForm U p 1 ↦ w.val a i) h
  choose f hf using fun (a : P.Inside U) (i : Fin r) ↦
    (closed_is_smooth (S.degree a.val a.property i) (hz a i)).exists
  have hm : P.Matching f := by
    intro a b ha hb hab
    funext i
    apply asCurrent_injective
    rw [(hf _ i).2.2,a.asCurrent_transform b hab]
    have he : (fun j ↦ asCurrent b.domain (f ⟨b,hb⟩ j)) = S.val ⟨b,hb⟩ :=
      funext fun j ↦ (hf _ j).2.2
    rw [he,S.change a b ha hb hab]
  let v : P.Form U p 0 := ⟨f,hm,fun a ha i ↦ (hf ⟨a,ha⟩ i).1⟩
  have hv : P.embedForm U p 0 v = S := CurrentForm.ext fun a ha i ↦ (hf ⟨a,ha⟩ i).2.2
  exact ⟨v,⟨Form.ext fun a ha i ↦ (hf ⟨a,ha⟩ i).2.1,hv⟩,
    fun _ hw ↦ P.embedForm_injective _ _ _ (hw.2.trans hv.symm)⟩

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
