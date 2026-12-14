module

public import ANNS.ChapterI.NonnegativeCohomologyAdapter

/-! # Cohomology equivalences for actual nonnegative complexes

The degree-zero boundary is preserved explicitly. This adapter is used to
identify native open forms on the top open with genuine global bundle forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.NonnegativeCohomology

variable {C D : ℕ → Type*} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    [∀ n,AddCommGroup (D n)] [∀ n,Module ℂ (D n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)
    (ε : ∀ n,D n →ₗ[ℂ] D (n+1)) (hε : ∀ n x,ε (n+1) (ε n x)=0)
    (e : ∀ n,C n ≃ₗ[ℂ] D n) (he : ∀ n x,e (n+1) (δ n x)=ε n (e n x))

def cyclesEquiv (n : ℕ) : cycles δ n ≃ₗ[ℂ] cycles ε n where
  toFun x := ⟨e n x.val,by
    change ε n (e n x.val)=0
    rw [← he,x.property,map_zero]⟩
  invFun x := ⟨(e n).symm x.val,by
    change δ n ((e n).symm x.val)=0
    apply (e (n+1)).injective
    rw [he,LinearEquiv.apply_symm_apply,x.property,map_zero]⟩
  left_inv x := Subtype.ext ((e n).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((e n).apply_symm_apply x.val)
  map_add' x y := Subtype.ext ((e n).map_add x.val y.val)
  map_smul' z x := Subtype.ext ((e n).map_smul z x.val)

theorem cyclesEquiv_boundaries (n : ℕ) :
    (boundaries δ hδ n).map (cyclesEquiv δ ε e he n).toLinearMap=boundaries ε hε n := by
  cases n with
  | zero => exact Submodule.map_bot _
  | succ n =>
    apply le_antisymm
    · rintro _ ⟨x,⟨u,rfl⟩,rfl⟩
      exact ⟨e n u,Subtype.ext (he n u).symm⟩
    · rintro _ ⟨u,rfl⟩
      refine ⟨boundary δ hδ n ((e n).symm u),⟨(e n).symm u,rfl⟩,?_⟩
      apply Subtype.ext
      change e (n+1) (δ n ((e n).symm u))=ε n u
      rw [he,LinearEquiv.apply_symm_apply]

def cohomologyEquiv (n : ℕ) : Cohomology δ hδ n ≃ₗ[ℂ] Cohomology ε hε n :=
  Submodule.Quotient.equiv _ _ (cyclesEquiv δ ε e he n)
    (cyclesEquiv_boundaries δ hδ ε hε e he n)

theorem cohomologyEquiv_classOf (n : ℕ) (x : cycles δ n) :
    cohomologyEquiv δ hδ ε hε e he n (classOf δ hδ n x)=
      classOf ε hε n (cyclesEquiv δ ε e he n x) := rfl

end ANNS.NonnegativeCohomology
