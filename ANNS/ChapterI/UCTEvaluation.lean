module

public import ANNS.ChapterI.UCTExt

/-! # Surjectivity and kernel of evaluation for a chain complex
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
universe u v w

namespace ANNS.UniversalCoefficients

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ)
  (M : Type u) [AddCommGroup M] [Module R M]

open ChainCohomology

theorem evaluation_surjective (q : ℕ)
    [Projective (ModuleCat.of R (K.sc q).g.hom.range)] :
    Surjective (evaluation K M q) := by
  intro f
  obtain ⟨t,ht⟩ := iota_surjective (K.sc q) M
    (f.comp (homologyQuotientEquiv K q).symm.toLinearMap)
  refine ⟨t,?_⟩
  apply LinearMap.ext
  intro x
  change (DualHomology.iota _ _ _ t) (homologyQuotientEquiv K q x) = _
  rw [ht]
  exact congrArg f ((homologyQuotientEquiv K q).symm_apply_apply x)

def kerEval (q : ℕ) [Projective (K.sc q).X₃] :
    (evaluation K M q).ker ≃ₗ[R]
      Ext (ModuleCat.of R ((K.sc q).X₃ ⧸ (K.sc q).g.hom.range)) (ModuleCat.of R M) 1 := by
  refine (LinearEquiv.ofEq _ _ ?_).trans (kernelExt (K.sc q) M)
  exact LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr
      (LinearEquiv.arrowCongr (homologyQuotientEquiv K q).symm
        (LinearEquiv.refl R M)).injective)

theorem consecutive (q : ℕ) :
    ModuleCat.of R ((K.sc (q+1)).X₃ ⧸ (K.sc (q+1)).g.hom.range) = Q (K.sc q) := by
  change ModuleCat.of R (K.X ((ComplexShape.down ℕ).next (q+1)) ⧸
    (K.d (q+1) _).hom.range) = ModuleCat.of R (K.X q ⧸ (K.d ((ComplexShape.down ℕ).prev q) q).hom.range)
  rw [(ComplexShape.down ℕ).next_eq' (i := q+1) (j := q) (by simp),ChainComplex.prev]

def kernelEquivExt (q : ℕ) [Projective (K.sc (q+1)).X₃]
    [Projective (ModuleCat.of R (K.sc q).g.hom.range)] :
    (evaluation K M (q+1)).ker ≃ₗ[R] Ext (K.homology q) (ModuleCat.of R M) 1 := by
  have e := kerEval K M (q+1)
  rw [consecutive K q] at e
  letI : Projective (opcycleSequence (K.sc q)).X₃ :=
    inferInstanceAs (Projective (ModuleCat.of R (K.sc q).g.hom.range))
  exact e.trans (extRestrictEquiv _ _ (opcycleSequence_exact (K.sc q)))

end ANNS.UniversalCoefficients
