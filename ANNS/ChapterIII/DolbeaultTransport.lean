module

public import ANNS.ChapterI.NonnegativeCohomologyMaps

/-! # ANNS III.2.115. Transport of classes along isomorphic complexes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology
variable {C D : ℕ → Type} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    [∀ n,AddCommGroup (D n)] [∀ n,Module ℂ (D n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)
    (ε : ∀ n,D n →ₗ[ℂ] D (n+1)) (hε : ∀ n x,ε (n+1) (ε n x)=0)

    (e : ∀ j,C j ≃ₗ[ℂ] D j)
    (he : ∀ j x, e (j+1) (δ j x) = ε j (e j x))

include he in
theorem inverse_commutes (j : ℕ) (x : D j) :
    (e (j+1)).symm (ε j x) = δ j ((e j).symm x) := by
  apply (e (j+1)).injective
  rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]

def transport (j : ℕ) : Cohomology δ hδ j ≃ₗ[ℂ] Cohomology ε hε j where
  toLinearMap := cohomologyMap δ hδ ε hε (fun k ↦ (e k).toLinearMap) he j
  invFun := cohomologyMap ε hε δ hδ (fun k ↦ (e k).symm.toLinearMap)
    (inverse_commutes δ ε e he) j
  left_inv x := by
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply congrArg (classOf δ hδ j)
    exact Subtype.ext ((e j).symm_apply_apply v.val)
  right_inv y := by
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply congrArg (classOf ε hε j)
    exact Subtype.ext ((e j).apply_symm_apply v.val)

theorem transport_class (j : ℕ) (v : cycles δ j) :
    transport δ hδ ε hε e he j (classOf δ hδ j v) =
      classOf ε hε j (cyclesMap δ ε (fun k ↦ (e k).toLinearMap) he j v) := rfl

end ANNS.ChapterIII.DolbeaultQuotient
