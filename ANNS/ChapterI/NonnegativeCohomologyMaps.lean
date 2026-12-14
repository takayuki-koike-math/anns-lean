module

public import ANNS.ChapterI.NonnegativeCohomologyAdapter

/-! # Maps of actual nonnegative cohomology quotients -/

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
    (f : ∀ n,C n →ₗ[ℂ] D n) (hf : ∀ n x,f (n+1) (δ n x)=ε n (f n x))

def cyclesMap (n : ℕ) : cycles δ n →ₗ[ℂ] cycles ε n :=
  ((f n).comp (cycles δ n).subtype).codRestrict _ (fun x ↦ by
    change ε n (f n x.val)=0
    rw [← hf,x.property,map_zero])

theorem cyclesMap_boundaries (n : ℕ) :
    boundaries δ hδ n ≤ (boundaries ε hε n).comap (cyclesMap δ ε f hf n) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨x,rfl⟩
    exact ⟨f n x,Subtype.ext (hf n x).symm⟩

def cohomologyMap (n : ℕ) : Cohomology δ hδ n →ₗ[ℂ] Cohomology ε hε n :=
  (boundaries δ hδ n).mapQ (boundaries ε hε n) (cyclesMap δ ε f hf n)
    (cyclesMap_boundaries δ hδ ε hε f hf n)

theorem cohomologyMap_classOf (n : ℕ) (x : cycles δ n) :
    cohomologyMap δ hδ ε hε f hf n (classOf δ hδ n x)=
      classOf ε hε n (cyclesMap δ ε f hf n x) := rfl

end ANNS.NonnegativeCohomology
