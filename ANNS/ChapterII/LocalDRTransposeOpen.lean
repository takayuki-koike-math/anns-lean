module

public import ANNS.ChapterII.LocalDRTransposeClass

/-! # ANNS II.3.65, II.3.73. The representative formula after restriction to nonnegative cochain degrees. -/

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

theorem unsigned_class (n : ℕ) (hz : ∀ k, n < k → Subsingleton (C k))
    (p q : ℕ) (h : p+q=n)
    (x : NonnegativeCohomology.cycles (IntegerCochain.d (integerComplex δ hδ n)) q)
    (y : NonnegativeCohomology.cycles (IntegerCochain.d (integerComplex d hd n)) q)
    (hxy : (integerMap d δ hd hδ f hf n).f q x.val = y.val) :
    nonnegativeUnsignedEquiv d hd n hz p q h
      (NonnegativeCohomology.classOf _ (IntegerCochain.d_square (integerComplex d hd n)) q y) =
    cohomologyMap d δ hd hδ f hf p
      (integerUnsignedEquivAt δ hδ n p q (by omega)
        (IntegerCochain.homologyClass (integerComplex δ hδ n) q x)) := by
  let K := integerComplex δ hδ n
  let L := integerComplex d hd n
  let φ := integerMap d δ hd hδ f hf n
  have ht : Subsingleton (L.X (-1)) := integerObject_below d hd n hz (-1) (by norm_num)
  have he : (HomologicalComplex.homologyMap φ q).hom (IntegerCochain.homologyClass K q x) =
      IntegerCochain.homologyClass L q y :=
    ModuleHomologyRepresentatives.homologyMap_cyclesMk K q (q+1 : ℕ)
      (by simp) L φ x.val x.property y.val y.property hxy
  rw [← unsigned_map,he,← IntegerCochain.homologyEquiv_homologyClass L]
  change integerUnsignedEquivAt d hd n p q _
    ((IntegerCochain.homologyEquiv L q).symm (IntegerCochain.homologyEquiv L q _)) = _
  rw [LinearEquiv.symm_apply_apply]

end Transpose

end ANNS.ChapterII.LocalDeRham
