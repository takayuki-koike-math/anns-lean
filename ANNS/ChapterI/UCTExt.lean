module

public import ANNS.ChapterI.UCTOpcycles
public import ANNS.ChapterI.SimplicialProjectiveChains

/-! # Ext¹ of the cokernel equals Ext¹ of homology by exactness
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

variable {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{u} R)) (A : ModuleCat.{u} R)

def extRestrict : Ext S.X₂ A 1 →ₗ[R] Ext S.X₁ A 1 :=
  (Ext.mk₀ S.f).precompOfLinear R A (zero_add 1)

def extRestrictEquiv (hS : S.ShortExact) [Projective S.X₃] :
    Ext S.X₂ A 1 ≃ₗ[R] Ext S.X₁ A 1 :=
  LinearEquiv.ofBijective (extRestrict S A) ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro e he
    obtain ⟨p,hp⟩ := Ext.contravariant_sequence_exact₂ hS A e he
    rw [← hp,Ext.eq_zero_of_projective p]
    exact map_zero ((Ext.mk₀ S.g).precompOfLinear R A (zero_add 1)),by
    intro e
    exact Ext.contravariant_sequence_exact₁ hS A e (n₁ := 2) (by rfl)
      (Ext.eq_zero_of_projective _)⟩

def pullbackKernel [Projective S.X₂] :
    (ExtPresentation.pullback R S A).ker ≃ₗ[R] Ext S.X₃ A 1 :=
  LinearEquiv.ofTop _ (LinearMap.ker_eq_top.mpr (by
    apply LinearMap.ext
    intro e
    exact Ext.eq_zero_of_projective _))

def kernelExt (M : Type u) [AddCommGroup M] [Module R M] [Projective S.X₃] :
    (DualHomology.iota (M := M) S.f.hom S.g.hom (sq S)).ker ≃ₗ[R]
      Ext (ModuleCat.of R (S.X₃ ⧸ S.g.hom.range)) (ModuleCat.of R M) 1 := by
  let : Projective (LinearMapSequences.rangeSequence S.g.hom).X₂ :=
    inferInstanceAs (Projective S.X₃)
  exact (ChapterI.lemma_5_7_i _ _ _).trans (pullbackKernel _ _)

theorem iota_surjective (M : Type u) [AddCommGroup M] [Module R M]
    [Projective (ModuleCat.of R S.g.hom.range)] :
    Surjective (DualHomology.iota (M := M) S.f.hom S.g.hom (sq S)) := by
  let : Projective (LinearMapSequences.kernelSequence S.g.hom).X₃ :=
    inferInstanceAs (Projective (ModuleCat.of R S.g.hom.range))
  intro l
  change l ∈ (DualHomology.iota (M := M) S.f.hom S.g.hom (sq S)).range
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply ChapterI.lemma_5_7_ii_injective
  rw [map_zero]
  exact Subtype.ext (Ext.eq_zero_of_projective _)

end ANNS.UniversalCoefficients
