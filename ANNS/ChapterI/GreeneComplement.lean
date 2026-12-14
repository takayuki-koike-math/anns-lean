module

public import ANNS.ChapterI.SmoothLocalInverse
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Extending an injective derivative to invertible normal coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Extra (E F : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :=
  Fin (finrank ℝ F - finrank ℝ E) → ℝ

theorem complete_derivative (f : E →L[ℝ] F) (hf : Injective f) :
    ∃ A : (E × Extra E F) ≃L[ℝ] F,∀ x,A (x,0) = f x := by
  obtain ⟨W,hw⟩ := f.toLinearMap.range.exists_isCompl
  let R := LinearEquiv.ofInjective f.toLinearMap hf
  let S : Extra E F ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by
    have h := Submodule.finrank_add_eq_of_isCompl hw
    rw [← R.finrank_eq] at h
    simp only [Extra,finrank_pi,Fintype.card_fin]
    omega)
  let A := (R.prodCongr S.toLinearEquiv).trans (Submodule.prodEquivOfIsCompl _ _ hw)
  refine ⟨A.toContinuousLinearEquiv,fun x ↦ ?_⟩
  change f x + (S 0 : F) = f x
  simp

theorem normal_coordinates {f : E → F} {U : Set E} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ U) (hi : Injective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph (E × Extra E F) F,(x,0) ∈ e.source ∧
      (∀ y,e (y,0) = f y) ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨A,hA⟩ := complete_derivative _ hi
  let L := A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E (Extra E F))
  let g : E × Extra E F → F := fun w ↦ f w.1 + L w.2
  have hd : ContDiffOn ℝ ∞ g (Prod.fst ⁻¹' U) :=
    (hf.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz)).add (L.contDiff.comp contDiff_snd).contDiffOn
  have hfg := ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hinv : (fderiv ℝ g (x,0)).IsInvertible := by
    have dd := (hfg.comp (x,(0 : Extra E F)) (hasFDerivAt_fst)).add
      (L.hasFDerivAt.comp (x,0) hasFDerivAt_snd)
    refine ⟨A,?_⟩
    rw [show fderiv ℝ g (x,0) = _ from dd.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change A w = fderiv ℝ f x w.1 + A (0,w.2)
    rw [← hA,← map_add]
    simp
  obtain ⟨e,he,_,heq,hs,ht⟩ := SmoothLocalInverse.exists_coordinates
    (ho.preimage continuous_fst) hd (a := (x,0)) hx hinv
  exact ⟨e,he,fun y ↦ by simp [heq,g],hs,ht⟩

end ANNS.GreeneWu
