module

public import ANNS.ChapterII.LocalDRTransposeClass

/-! # ANNS II.3.65, II.3.73. Signed to unsigned comparison for every continuous test chain map. -/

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


theorem unsigned_natural (n p q : ℕ) (h : (n : ℤ) - p = q)
    (x : (integerComplex δ hδ n).homology q) :
    integerUnsignedEquivAt d hd n p q h
        ((HomologicalComplex.homologyMap (integerMap d δ hd hδ f hf n) q).hom x) =
      cohomologyMap d δ hd hδ f hf p (integerUnsignedEquivAt δ hδ n p q h x) := by
  let K := integerComplex δ hδ n
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ q)).mp inferInstance x
  have ha : IntegerCochain.d K q (K.iCycles q z) = 0 := by
    change K.d q ((q+1 : ℕ) : ℤ) (K.iCycles q z) = 0
    rw [← ModuleCat.comp_apply,HomologicalComplex.iCycles_d]
    rfl
  let a : NonnegativeCohomology.cycles (IntegerCochain.d K) q := ⟨K.iCycles q z,ha⟩
  have hrep : IntegerCochain.homologyClass K q a = x := by
    refine Eq.trans ?_ hz
    unfold IntegerCochain.homologyClass
    apply congrArg (K.homologyπ q).hom
    apply (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance
    exact K.i_cyclesMk _ _ _ _
  rw [← hrep]
  exact unsigned_map d δ hd hδ f hf n p q h a

end Transpose

end ANNS.ChapterII.LocalDeRham
