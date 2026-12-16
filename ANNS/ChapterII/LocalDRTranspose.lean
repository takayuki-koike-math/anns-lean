module

public import ANNS.ChapterI.IntegerCurrentMaps

/-! # ANNS II.3.65, II.3.73. Termwise equivalences of test spaces and the signed integer-degree complex. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

namespace Transpose
open ContinuousDualComplex
universe u
variable {C D : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,ContinuousConstSMul ℂ (C p)]
    [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    [∀ p,TopologicalSpace (D p)] [∀ p,ContinuousConstSMul ℂ (D p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (δ : ∀ p,D p →L[ℂ] D (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0) (hδ : ∀ p,(δ (p+1)).comp (δ p)=0)

theorem doubleMap (f : ∀ p,C p →L[ℂ] D p) (hf : ∀ p η,δ p (f p η)=f (p+1) (d p η))
    (g : ∀ p,D p →L[ℂ] C p) (hg : ∀ p η,d p (g p η)=g (p+1) (δ p η))
    (h : ∀ p η, f p (g p η) = η) (n : ℕ) :
    integerMap d δ hd hδ f hf n ≫ integerMap δ d hδ hd g hg n = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro T
  by_cases hq : q ≤ n
  · let p := ((n : ℤ)-q).toNat
    have hp : (n : ℤ)-p=q := by omega
    apply (integerObjectEquivAt δ hδ n p q hp).injective
    refine (integerMap_object δ d hδ hd g hg n p q hp
      ((integerMap d δ hd hδ f hf n).f q T)).trans ?_
    rw [integerMap_object]
    exact ContinuousLinearMap.ext fun η ↦ congrArg
      (integerObjectEquivAt δ hδ n p q hp T) (h p η)
  · exact (integerObject_above δ hδ n q (by omega)).elim _ _

variable (e : ∀ p, C p ≃L[ℂ] D p) (he : ∀ p η, δ p (e p η) = e (p+1) (d p η))

include he in
omit [∀ p,ContinuousConstSMul ℂ (C p)] [∀ p,ContinuousConstSMul ℂ (D p)] in
theorem symm_d (p : ℕ) (f : D p) : d p ((e p).symm f) = (e (p+1)).symm (δ p f) := by
  apply (e (p+1)).injective
  rw [← he,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

def iso (n : ℕ) : integerComplex δ hδ n ≅ integerComplex d hd n where
  hom := integerMap d δ hd hδ (fun p ↦ (e p).toContinuousLinearMap) he n
  inv := integerMap δ d hδ hd (fun p ↦ (e p).symm.toContinuousLinearMap)
    (symm_d d δ e he) n
  hom_inv_id := doubleMap d δ hd hδ _ he _ (symm_d d δ e he)
    (fun p ↦ (e p).apply_symm_apply) n
  inv_hom_id := doubleMap δ d hδ hd _ (symm_d d δ e he) _ he
    (fun p ↦ (e p).symm_apply_apply) n

def homology (n : ℕ) (q : ℤ) :
    (integerComplex δ hδ n).homology q ≃ₗ[ℂ] (integerComplex d hd n).homology q :=
  (HomologicalComplex.homologyMapIso (iso d δ hd hδ e he n) q).toLinearEquiv

end Transpose

end ANNS.ChapterII.LocalDeRham
