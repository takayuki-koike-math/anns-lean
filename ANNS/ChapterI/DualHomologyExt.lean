module

public import ANNS.ChapterI.DualHomologyKernel
public import ANNS.ChapterI.DualHomologyCokernel
public import ANNS.ChapterI.LinearMapSequences

/-! # ANNS I.5.7–8: the Ext obstruction to dual homology

The comparison map is `DualHomology.iota`. Its kernel is the kernel of
`Ext¹(coker g,M) → Ext¹(C,M)`, and its cokernel injects into the kernel of
`Ext¹(im g,M) → Ext¹(B,M)`. All Ext groups are mathlib's derived-category Ext.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ANNS.ChapterI

universe u
variable {R A B C M : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
variable (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)

/-- I.5.7(i): the kernel of the natural map, identified with the stated Ext¹ kernel. -/
def lemma_5_7_i :
    (DualHomology.iota (M := M) f g hfg).ker ≃ₗ[R]
      (ExtPresentation.pullback R (LinearMapSequences.rangeSequence g) (ModuleCat.of R M)).ker := by
  let e₁ := DualHomology.kernelEquivCokernelRestriction (M := M) f g hfg
  let e₂ := ExtPresentation.linearCokernelEquivExtKernel R
    (LinearMapSequences.rangeSequence g) (ModuleCat.of R M)
    (LinearMapSequences.rangeSequence_shortExact g)
  exact e₁.trans e₂

/-- I.5.7(ii): the map from the cokernel into the second stated Ext¹ kernel. -/
def lemma_5_7_ii :
    ((DualHomology.Homology f g hfg →ₗ[R] M) ⧸ (DualHomology.iota (M := M) f g hfg).range) →ₗ[R]
      (ExtPresentation.pullback R (LinearMapSequences.kernelSequence g) (ModuleCat.of R M)).ker :=
  (ExtPresentation.linearCokernelEquivExtKernel R
    (LinearMapSequences.kernelSequence g) (ModuleCat.of R M)
    (LinearMapSequences.kernelSequence_shortExact g)).toLinearMap.comp
      (DualHomology.cokernelToRestriction f g hfg)

/-- The map asserted in I.5.7(ii) is injective. -/
theorem lemma_5_7_ii_injective : Function.Injective (lemma_5_7_ii (M := M) f g hfg) :=
  (ExtPresentation.linearCokernelEquivExtKernel R
    (LinearMapSequences.kernelSequence g) (ModuleCat.of R M)
    (LinearMapSequences.kernelSequence_shortExact g)).injective.comp
      (DualHomology.cokernelToRestriction_injective f g hfg)

/-- I.5.8(i): specialize the coefficient module of I.5.7 to the ring itself. -/
def corollary_5_8_i := lemma_5_7_i (M := R) f g hfg

/-- I.5.8(ii): the dual-module cokernel map. -/
def corollary_5_8_ii := lemma_5_7_ii (M := R) f g hfg

/-- Injectivity of the specialization in I.5.8(ii). -/
theorem corollary_5_8_ii_injective : Function.Injective (corollary_5_8_ii f g hfg) :=
  lemma_5_7_ii_injective (M := R) f g hfg

end ANNS.ChapterI
