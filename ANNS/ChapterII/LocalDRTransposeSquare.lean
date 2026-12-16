module

public import ANNS.ChapterII.LocalDRTranspose

/-! # ANNS II.3.65, II.3.73. Commutation of transposed squares on the full integer complexes. -/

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

    {P Q : ℕ → Type u} [∀ p,AddCommGroup (P p)] [∀ p,Module ℂ (P p)]
    [∀ p,TopologicalSpace (P p)] [∀ p,ContinuousConstSMul ℂ (P p)]
    [∀ p,AddCommGroup (Q p)] [∀ p,Module ℂ (Q p)]
    [∀ p,TopologicalSpace (Q p)] [∀ p,ContinuousConstSMul ℂ (Q p)]
    (a : ∀ p,P p →L[ℂ] P (p+1)) (b : ∀ p,Q p →L[ℂ] Q (p+1))
    (ha : ∀ p,(a (p+1)).comp (a p)=0) (hb : ∀ p,(b (p+1)).comp (b p)=0)

theorem square (f : ∀ p, C p →L[ℂ] D p) (hf : ∀ p η, δ p (f p η) = f (p+1) (d p η))
    (g : ∀ p, P p →L[ℂ] Q p) (hg : ∀ p η, b p (g p η) = g (p+1) (a p η))
    (u : ∀ p, C p →L[ℂ] P p) (hu : ∀ p η, a p (u p η) = u (p+1) (d p η))
    (v : ∀ p, D p →L[ℂ] Q p) (hv : ∀ p η, b p (v p η) = v (p+1) (δ p η))
    (comm : ∀ p x, g p (u p x) = v p (f p x)) (n : ℕ) :
    integerMap a b ha hb g hg n ≫ integerMap d a hd ha u hu n =
      integerMap δ b hδ hb v hv n ≫ integerMap d δ hd hδ f hf n := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro T
  by_cases hq : q ≤ n
  · let p := ((n : ℤ)-q).toNat
    have hp : (n : ℤ)-p=q := by omega
    apply (integerObjectEquivAt d hd n p q hp).injective
    change integerObjectEquivAt d hd n p q hp
      ((integerMap d a hd ha u hu n).f q ((integerMap a b ha hb g hg n).f q T)) =
      integerObjectEquivAt d hd n p q hp
        ((integerMap d δ hd hδ f hf n).f q ((integerMap δ b hδ hb v hv n).f q T))
    simp only [integerMap_object]
    exact ContinuousLinearMap.ext fun η ↦ congrArg
      (integerObjectEquivAt b hb n p q hp T) (comm p η)
  · exact (integerObject_above d hd n q (by omega)).elim _ _


theorem iso_square (f : ∀ p, C p ≃L[ℂ] D p) (hf : ∀ p η, δ p (f p η) = f (p+1) (d p η))
    (g : ∀ p, P p ≃L[ℂ] Q p) (hg : ∀ p η, b p (g p η) = g (p+1) (a p η))
    (u : ∀ p, C p →L[ℂ] P p) (hu : ∀ p η, a p (u p η) = u (p+1) (d p η))
    (v : ∀ p, D p →L[ℂ] Q p) (hv : ∀ p η, b p (v p η) = v (p+1) (δ p η))
    (comm : ∀ p x, g p (u p x) = v p (f p x)) (n : ℕ) :
    (iso a b ha hb g hg n).hom ≫ integerMap d a hd ha u hu n =
      integerMap δ b hδ hb v hv n ≫ (iso d δ hd hδ f hf n).hom :=
  square d δ hd hδ a b ha hb (fun p ↦ (f p).toContinuousLinearMap) hf
    (fun p ↦ (g p).toContinuousLinearMap) hg u hu v hv comm n

theorem square_homology {X Y P Q : CochainComplex (ModuleCat.{u} ℂ) ℤ}
    (e : X ≅ P) (f : Y ≅ Q) (i : X ⟶ Y) (j : P ⟶ Q)
    (h : e.hom ≫ j = i ≫ f.hom) (q : ℤ) (x : X.homology q) :
    (HomologicalComplex.homologyMap j q).hom
        ((HomologicalComplex.homologyMapIso e q).toLinearEquiv x) =
      (HomologicalComplex.homologyMapIso f q).toLinearEquiv
        ((HomologicalComplex.homologyMap i q).hom x) := by
  have he := congrArg (fun k : X ⟶ Q ↦ HomologicalComplex.homologyMap k q) h
  simp only [HomologicalComplex.homologyMap_comp] at he
  exact ConcreteCategory.congr_hom he x

end Transpose

end ANNS.ChapterII.LocalDeRham
