module

public import ANNS.ChapterI.IntegerCurrentComplex

/-! # Functoriality of the actual dimension-reindexed current complex

Continuous maps of test complexes act contravariantly. The object formula
identifies every map with its actual strong-dual transpose.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Function

namespace ANNS.ContinuousDualComplex

universe u
variable {C D : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,ContinuousConstSMul ℂ (C p)]
    [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    [∀ p,TopologicalSpace (D p)] [∀ p,ContinuousConstSMul ℂ (D p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (δ : ∀ p,D p →L[ℂ] D (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0) (hδ : ∀ p,(δ (p+1)).comp (δ p)=0)
    (f : ∀ p,C p →L[ℂ] D p)
    (hf : ∀ p η,δ p (f p η)=f (p+1) (d p η)) (n : ℕ)

def signedMap : signedComplex δ hδ n ⟶ signedComplex d hd n :=
  ChainComplex.ofHom (fun p ↦ ModuleCat.ofHom (transpose f p).toLinearMap) (fun p ↦ by
    simp only [signedComplex,complex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro T
    change differential (scaledTest d (CurrentSigns.sign n)) p (transpose f (p+1) T)=
      transpose f p (differential (scaledTest δ (CurrentSigns.sign n)) p T)
    rw [scaled_differential,scaled_differential,map_smul,transpose_differential d δ f hf])

def integerMap : integerComplex δ hδ n ⟶ integerComplex d hd n :=
  HomologicalComplex.extendMap (signedMap d δ hd hδ f hf n) (ComplexShape.embeddingUpIntLE n)

theorem integerMap_object (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q)
    (T : (integerComplex δ hδ n).X q) :
    integerObjectEquivAt d hd n p q h ((integerMap d δ hd hδ f hf n).f q T)=
      transpose f p (integerObjectEquivAt δ hδ n p q h T) := by
  have hh : (integerMap d δ hd hδ f hf n).f q ≫
      ((signedComplex d hd n).extendXIso (ComplexShape.embeddingUpIntLE n) h).hom =
      ((signedComplex δ hδ n).extendXIso (ComplexShape.embeddingUpIntLE n) h).hom ≫
        (signedMap d δ hd hδ f hf n).f p := by
    rw [integerMap,HomologicalComplex.extendMap_f _ (ComplexShape.embeddingUpIntLE n) h]
    simp
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) T

end ANNS.ContinuousDualComplex

namespace ANNS.ContinuousDualComplex
universe u
variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,ContinuousConstSMul ℂ (C p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (hd : ∀ p,(d (p+1)).comp (d p)=0) (n : ℕ)

theorem integer_d_object (p : ℕ) (q r : ℤ) (hq : (n : ℤ)-(p+1 : ℕ)=q)
    (hr : (n : ℤ)-p=r) (T : (integerComplex d hd n).X q) :
    integerObjectEquivAt d hd n p r hr ((integerComplex d hd n).d q r T)=
      differential (scaledTest d (CurrentSigns.sign n)) p
        (integerObjectEquivAt d hd n (p+1) q hq T) := by
  subst q
  subst r
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (integer_d d hd n p)) T

end ANNS.ContinuousDualComplex
