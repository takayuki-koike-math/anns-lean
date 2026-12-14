module

public import ANNS.ChapterI.IntegralSimplicialFunctionCochains
public import ANNS.ChapterI.IntegralCochainAlgebra

/-! # Function cochains are the actual integer-chain duals

The identification evaluates on mathlib's actual simplex generators.
It uses the canonical coproduct/direct-sum isomorphism and respects
the alternating boundary, with no homology comparison as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
open scoped Simplicial DirectSum BigOperators Classical

namespace ANNS.Integral.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F]

abbrev integerComplex := X.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))

def chainDirectSumEquiv (n : ℕ) : (integerComplex X).X n ≃ₗ[ℤ]
    ⨁ _ : X _⦋n⦌,ULift.{u} ℤ :=
  (ModuleCat.coprodIsoDirectSum (fun _ : X _⦋n⦌ ↦ ModuleCat.of ℤ (ULift.{u} ℤ))).toLinearEquiv

theorem chainDirectSumEquiv_symm_lof (n : ℕ) (s : X _⦋n⦌) (a : ULift.{u} ℤ) :
    (chainDirectSumEquiv X n).symm (DirectSum.lof ℤ _ (fun _ ↦ ULift.{u} ℤ) s a)=
      (X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom a :=
  congrArg (fun k : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integerComplex X).X n ↦ k.hom a)
    (ModuleCat.lof_coprodIsoDirectSum_inv (fun _ : X _⦋n⦌ ↦ ModuleCat.of ℤ (ULift.{u} ℤ)) s)

def functionEquiv (n : ℕ) : ((integerComplex X).X n →ₗ[ℤ] F) ≃ₗ[ℤ] Cochain X F n :=
  (Integral.CochainAlgebra.homCongrLeft (F := F) (chainDirectSumEquiv X n)).trans
    (Integral.CochainAlgebra.directSumIntHomEquiv (X _⦋n⦌) F)

theorem functionEquiv_apply (n : ℕ) (f : (integerComplex X).X n →ₗ[ℤ] F) (s : X _⦋n⦌) :
    functionEquiv X F n f s=f ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1)) := by
  change f ((chainDirectSumEquiv X n).symm
    (DirectSum.lof ℤ _ (fun _ ↦ ULift.{u} ℤ) s (ULift.up 1)))=_
  rw [chainDirectSumEquiv_symm_lof]

theorem functionEquiv_symm_generator (n : ℕ) (f : Cochain X F n) (s : X _⦋n⦌) :
    (functionEquiv X F n).symm f ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1))=f s := by
  rw [← functionEquiv_apply,LinearEquiv.apply_symm_apply]

theorem functional_ext (n : ℕ) {f g : (integerComplex X).X n →ₗ[ℤ] F}
    (h : ∀ s,f ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1))=g ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1))) : f=g := by
  apply (functionEquiv X F n).injective
  funext s
  simpa only [functionEquiv_apply] using h s

end ANNS.Integral.SimplicialCochains
