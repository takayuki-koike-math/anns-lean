module

public import ANNS.ChapterI.GaugeVectorCore
public import ANNS.ChapterI.GaugeReduction

/-! # Extracting the GLᵣ(ℂ) atlas from an arbitrary mathlib vector bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Vector

open Matrix
open scoped MatrixGroups
variable (X : Type u) [TopologicalSpace X] (r : ℕ)
open scoped Bundle

open FiberBundle

variable {r X}

theorem matrix_apply (T : Model r →L[ℂ] Model r) (v : Model r) :
    ((asOperator r).symm T) *ᵥ v = T v :=
  congrArg (fun f ↦ f v) ((asOperator r).apply_symm_apply T)

def unitOfEquiv (T : Model r ≃L[ℂ] Model r) : GLr r where
  val := (asOperator r).symm T
  inv := (asOperator r).symm T.symm
  val_inv := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,matrix_apply,matrix_apply,one_mulVec]
    exact T.apply_symm_apply _
  inv_val := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,matrix_apply,matrix_apply,one_mulVec]
    exact T.symm_apply_apply _

theorem unit_apply (T : Model r ≃L[ℂ] Model r) (v : Model r) :
    unitOfEquiv T • v = T v := matrix_apply _ _

variable (r) (E : X → Type*) [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace (Model r) E)]
  [FiberBundle (Model r) E] [VectorBundle ℂ (Model r) E]

theorem chart_unit_continuous (e e' : Trivialization (Model r) (π (Model r) E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContinuousOn (fun x ↦ unitOfEquiv (e.coordChangeL ℂ e' x)) (e.baseSet ∩ e'.baseSet) := by
  have h := (asOperator r).symm.toLinearMap.continuous_of_finiteDimensional
  rw [continuousOn_iff_continuous_domRestrict,Units.continuous_iff]
  constructor
  · exact continuousOn_iff_continuous_domRestrict.mp
      (h.comp_continuousOn (continuousOn_coordChange ℂ e e'))
  · suffices hc : ContinuousOn (fun x ↦ (asOperator r).symm
        ((e.coordChangeL ℂ e' x).symm : _ →L[ℂ] _)) (e.baseSet ∩ e'.baseSet) from
      continuousOn_iff_continuous_domRestrict.mp hc
    refine ((h.comp_continuousOn (continuousOn_coordChange ℂ e' e)).mono
      (inter_comm e.baseSet e'.baseSet).le).congr ?_
    intro x hx
    change (asOperator r).symm ((e.coordChangeL ℂ e' x).symm : _ →L[ℂ] _) = _
    rw [e.symm_coordChangeL e' hx.symm]
    rfl

def nativeAtlas : Atlas X X (TotalSpace (Model r) E) (GLr r) (Model r) (π (Model r) E) where
  trivialization := trivializationAt (Model r) E
  cover x := ⟨x,mem_baseSet_trivializationAt _ _ x⟩
  transition i j x := unitOfEquiv ((trivializationAt (Model r) E j).coordChangeL ℂ
    (trivializationAt (Model r) E i) x)
  continuousOn_transition i j := by rw [inter_comm]; exact chart_unit_continuous r E _ _
  transition_formula i j x hi hj v := by
    rw [unit_apply]
    exact Trivialization.apply_symm_apply_eq_coordChangeL _ _ ⟨hj,hi⟩ v

end ANNS.CousinData.Vector
