module

public import ANNS.ChapterII.FreeFamilyChange

/-! # ANNS II.3.103, Stacks 01C6. An elementary spanning lemma and finite-type tensor products. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Family

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


open scoped TensorProduct
open RankDescent
variable {K : Type u}

theorem tensor_span {R A B : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (v : I → A) (w : K → B)
    (hv : Submodule.span R (Set.range v) = ⊤) (hw : Submodule.span R (Set.range w) = ⊤) :
    Submodule.span R (Set.range (fun i : I × K ↦ v i.1 ⊗ₜ[R] w i.2)) = ⊤ := by
  let P := Submodule.span R (Set.range (fun i : I × K ↦ v i.1 ⊗ₜ[R] w i.2))
  suffices h : ∀ a b, a ⊗ₜ[R] b ∈ P by
    apply top_unique
    intro z hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add _ _ ha hb => exact P.add_mem ha hb
  intro a b
  have ha : a ∈ Submodule.span R (Set.range v) := hv.symm ▸ Submodule.mem_top
  have hb : b ∈ Submodule.span R (Set.range w) := hw.symm ▸ Submodule.mem_top
  refine Submodule.span_induction₂ (p := fun a b _ _ ↦ a ⊗ₜ[R] b ∈ P)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨(i,j),rfl⟩
  · intro b _
    rw [TensorProduct.zero_tmul]
    exact P.zero_mem
  · intro a _
    rw [TensorProduct.tmul_zero]
    exact P.zero_mem
  · intro _ _ _ _ _ _ h k
    rw [TensorProduct.add_tmul]
    exact P.add_mem h k
  · intro _ _ _ _ _ _ h k
    rw [TensorProduct.tmul_add]
    exact P.add_mem h k
  · intro r _ _ _ _ h
    rw [← TensorProduct.smul_tmul']
    exact P.smul_mem r h
  · intro r _ _ _ _ h
    rw [TensorProduct.tmul_smul]
    exact P.smul_mem r h

theorem generates_tensor {v : I → sec M U} {w : K → sec N V}
    (hv : Generates v) (hw : Generates w) :
    Generates (fun i : I × K ↦ pureTensor
      (resM (inf_le_left : U ⊓ V ≤ U) (v i.1)) (resM inf_le_right (w i.2))) := by
  intro x hx
  apply span_map (fun i : I × K ↦ germ M hx.1 (v i.1) ⊗ₜ[X.presheaf.stalk x] germ N hx.2 (w i.2))
    _ (tensorEquiv M N x).symm.toLinearMap (tensorEquiv M N x).symm.surjective
  · intro i
    rw [LinearEquiv.coe_coe,← germ_res (inf_le_left : U ⊓ V ≤ U) (v i.1) hx,
      ← germ_res (inf_le_right : U ⊓ V ≤ V) (w i.2) hx,tensorEquiv_symm_pure]
  · exact tensor_span _ _ (hv x hx.1) (hw x hx.2)

theorem tensor_finiteType (hm : M.IsFiniteType) (hn : N.IsFiniteType) :
    ((Modules.tensor N).obj M).IsFiniteType := by
  apply finiteType_iff.mpr
  intro y
  obtain ⟨D,hd,I,hI,v,hv⟩ := finiteType_iff.mp hm y
  obtain ⟨T,ht,K,hK,w,hw⟩ := finiteType_iff.mp hn y
  exact ⟨D ⊓ T,⟨hd,ht⟩,I × K,inferInstance,_,generates_tensor hv hw⟩

end ANNS.ChapterII.Ringed.FreeGerms.Family
