module

public import ANNS.ChapterI.UCTFree
public import ANNS.ChapterI.UCTEvaluation

/-! # Universal coefficient sequence for every free chain complex over a PID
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
variable [IsDomain R] [IsPrincipalIdealRing R] (hK : ∀ q, Module.Free R (K.X q))

open ChainCohomology

include hK

theorem range_projective (q : ℕ) :
    Projective (ModuleCat.of R (K.sc q).g.hom.range) := by
  let : Module.Free R (K.sc q).X₃ := hK _
  let : Module.Free R (K.sc q).g.hom.range := PIDSubmodule.free _
  exact ModuleCat.projective_of_categoryTheory_projective _

theorem onto (q : ℕ) : Surjective (evaluation K M q) := by
  let := range_projective K hK q
  exact evaluation_surjective K M q

/-- The zero-degree evaluation has trivial kernel, with no coefficient hypothesis. -/
theorem zero_bijective : Bijective (evaluation K M 0) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,onto K M hK 0⟩
  intro z hz
  let : Module.Free R (K.sc 0).X₃ := hK _
  let : Projective (K.sc 0).X₃ := ModuleCat.projective_of_categoryTheory_projective _
  have hg : (K.sc 0).g.hom.range = ⊥ := by
    rw [show (K.sc 0).g = 0 by simp [HomologicalComplex.sc]]
    exact LinearMap.range_zero
  let : Module.Free R ((K.sc 0).X₃ ⧸ (K.sc 0).g.hom.range) :=
    Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hg).symm
  let : Projective (ModuleCat.of R ((K.sc 0).X₃ ⧸ (K.sc 0).g.hom.range)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have h : (⟨z,hz⟩ : (evaluation K M 0).ker) = 0 := by
    apply (kerEval K M 0).injective
    rw [map_zero]
    exact Ext.eq_zero_of_projective _
  exact congrArg Subtype.val h

def kernel (q : ℕ) :
    (evaluation K M (q+1)).ker ≃ₗ[R] Ext (K.homology q) (ModuleCat.of R M) 1 := by
  letI : Module.Free R (K.sc (q+1)).X₃ := hK _
  letI : Projective (K.sc (q+1)).X₃ := ModuleCat.projective_of_categoryTheory_projective _
  letI := range_projective K hK q
  exact kernelEquivExt K M q

def inclusion (q : ℕ) :
    Ext (K.homology q) (ModuleCat.of R M) 1 →ₗ[R] cohomology K M (q+1) :=
  (evaluation K M (q+1)).ker.subtype.comp (kernel K M hK q).symm.toLinearMap

theorem short_exact (q : ℕ) : Injective (inclusion K M hK q) ∧
    (inclusion K M hK q).range = (evaluation K M (q+1)).ker ∧
    Surjective (evaluation K M (q+1)) := by
  refine ⟨Subtype.val_injective.comp (kernel K M hK q).symm.injective,?_,onto K M hK _⟩
  rw [inclusion,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]

end ANNS.UniversalCoefficients
