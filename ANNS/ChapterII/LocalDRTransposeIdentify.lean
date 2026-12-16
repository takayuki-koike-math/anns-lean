module

public import ANNS.ChapterII.LocalDRTransposeNatural

/-! # ANNS II.3.65, II.3.73. Identify a class after transposition by its unsigned representative. -/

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

variable (f : ∀ p,C p →L[ℂ] D p) (hf : ∀ p η,δ p (f p η)=f (p+1) (d p η))


theorem unsigned_value (n p q : ℕ) (h : (n : ℤ)-p = q)
    (x : (integerComplex δ hδ n).homology q) (y : (integerComplex d hd n).homology q)
    (u : cycles δ p) (v : cycles d p)
    (hx : integerUnsignedEquivAt δ hδ n p q h x = classOf δ hδ p u)
    (hy : integerUnsignedEquivAt d hd n p q h y = classOf d hd p v)
    (hu : transposeCycles d δ f hf p u = v) :
    (HomologicalComplex.homologyMap (integerMap d δ hd hδ f hf n) q).hom x = y := by
  apply (integerUnsignedEquivAt d hd n p q h).injective
  rw [unsigned_natural,hx,hy,cohomologyMap_classOf,hu]

end Transpose

end ANNS.ChapterII.LocalDeRham
