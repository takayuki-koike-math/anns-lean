module

public import ANNS.ChapterI.NonnegativeCohomologyMaps

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Additivity and complex homogeneity of the actual quotient maps on cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open NonnegativeCohomology
variable {C D : ℕ → Type*} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    [∀ n,AddCommGroup (D n)] [∀ n,Module ℂ (D n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)
    (ε : ∀ n,D n →ₗ[ℂ] D (n+1)) (hε : ∀ n x,ε (n+1) (ε n x)=0)
    (f : ∀ n,C n →ₗ[ℂ] D n) (hf : ∀ n x,f (n+1) (δ n x)=ε n (f n x))
    (g : ∀ n,C n →ₗ[ℂ] D n) (hg : ∀ n x,g (n+1) (δ n x)=ε n (g n x))

theorem cohomology_smul (a : ℂ) (q : ℕ) (e : ∀ z, g q z = a • f q z) (x : Cohomology δ hδ q) :
    cohomologyMap δ hδ ε hε g hg q x = a • cohomologyMap δ hδ ε hε f hf q x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : cyclesMap δ ε g hg q z = a • cyclesMap δ ε f hf q z := Subtype.ext (e z.val)
  exact (congrArg (classOf ε hε q) h).trans ((classOf ε hε q).map_smul a _)

theorem cohomology_add (k : ∀ n,C n →ₗ[ℂ] D n) (hk : ∀ n x,k (n+1) (δ n x)=ε n (k n x))
    (q : ℕ) (e : ∀ z, k q z = f q z + g q z) (x : Cohomology δ hδ q) :
    cohomologyMap δ hδ ε hε k hk q x =
      cohomologyMap δ hδ ε hε f hf q x + cohomologyMap δ hδ ε hε g hg q x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : cyclesMap δ ε k hk q z = cyclesMap δ ε f hf q z + cyclesMap δ ε g hg q z :=
    Subtype.ext (e z.val)
  exact (congrArg (classOf ε hε q) h).trans ((classOf ε hε q).map_add _ _)

end ANNS.ChapterII.LocalDeRham.LinearPull
