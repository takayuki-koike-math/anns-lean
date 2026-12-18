module

public import Oka.BaseTensorPropagation

/-! The class of one generates the residue module over the original ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {E E' M N : Type}
variable [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
open scoped TensorProduct

variable (J : Ideal S)

def one : res φ (S ⧸ J) := (1 : S ⧸ J)

theorem mk_smul (r : R) :
    r • one φ J = (show res φ (S ⧸ J) from Ideal.Quotient.mk J (φ r)) :=
  mul_one (Ideal.Quotient.mk J (φ r))

theorem generate (s : ∀ y : S, ∃ r, y - φ r ∈ J) :
    Function.Surjective (fun x : M => one φ J ⊗ₜ[R] x) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul y x =>
    obtain ⟨y,rfl⟩ := (show Function.Surjective
      (fun t => (show res φ (S ⧸ J) from Ideal.Quotient.mk J t)) from Ideal.Quotient.mk_surjective) y
    obtain ⟨r,hr⟩ := s y
    refine ⟨r • x,?_⟩
    change one φ J ⊗ₜ[R] (r • x) = _
    erw [← TensorProduct.smul_tmul,mk_smul]
    exact congrArg (fun w : res φ (S ⧸ J) => w ⊗ₜ[R] x) (Ideal.Quotient.eq.mpr hr).symm
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,TensorProduct.tmul_add _ x y⟩

theorem vanish (I : Ideal R) (l : ∀ r ∈ I, φ r ∈ J) (x : M)
    (h : x ∈ I • (⊤ : Submodule R M)) : one φ J ⊗ₜ[R] x = 0 := by
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr y _
    rw [← TensorProduct.smul_tmul,mk_smul,Ideal.Quotient.eq_zero_iff_mem.mpr (l r hr)]
    change (0 : res φ (S ⧸ J)) ⊗ₜ[R] y = 0
    rw [TensorProduct.zero_tmul]
  · intro y z hy hz
    rw [TensorProduct.tmul_add,hy,hz,add_zero]
end Oka.Grauert.BaseTensor
