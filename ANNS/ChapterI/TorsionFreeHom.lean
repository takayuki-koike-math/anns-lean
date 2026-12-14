module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS I.7.22(i): duals, torsion and change of coefficients

Every map to a torsion-free module kills torsion. Over a PID, this reduces
the finite-module statement to mathlib's finite-projective dual/tensor
equivalence. The resulting isomorphism is the canonical evaluation map,
not merely an abstract isomorphism between its source and target.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open LinearMap Module

namespace ANNS.TorsionFreeHom

variable {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem torsion_le_ker [IsTorsionFree R N] (f : M →ₗ[R] N) :
    Submodule.torsion R M ≤ f.ker := by
  rintro x ⟨r, hr⟩
  change (r : R) • x = 0 at hr
  have hz : (r : R) • f x = 0 := by rw [← f.map_smul, hr, map_zero]
  exact (smul_eq_zero.mp hz).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp r.2)

/-- Precomposition with the torsion quotient, with its actual inverse. -/
def quotientHomEquiv [IsTorsionFree R N] :
    ((M ⧸ Submodule.torsion R M) →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] N) :=
  LinearEquiv.ofBijective ((Submodule.torsion R M).mkQ.lcomp R N) <| by
    constructor
    · intro f g h
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (Submodule.torsion R M).mkQ_surjective x
      exact LinearMap.congr_fun h y
    · intro f
      exact ⟨(Submodule.torsion R M).liftQ f (torsion_le_ker f), by ext; rfl⟩

@[simp] theorem quotientHomEquiv_apply [IsTorsionFree R N]
    (f : (M ⧸ Submodule.torsion R M) →ₗ[R] N) (x : M) :
    quotientHomEquiv f x = f ((Submodule.torsion R M).mkQ x) := rfl

@[simp] theorem quotientHomEquiv_symm_apply_mkQ [IsTorsionFree R N]
    (f : M →ₗ[R] N) (x : M) :
    quotientHomEquiv.symm f ((Submodule.torsion R M).mkQ x) = f x :=
  LinearMap.congr_fun (quotientHomEquiv.apply_symm_apply f) x

variable [IsPrincipalIdealRing R] [Module.Finite R M] [IsTorsionFree R N]

/-- The canonical map in I.7.22(i), over any PID and torsion-free coefficients. -/
def dualTensorHomEquiv : Module.Dual R M ⊗[R] N ≃ₗ[R] (M →ₗ[R] N) :=
  (TensorProduct.congr (quotientHomEquiv (R := R) (M := M) (N := R)).symm
    (LinearEquiv.refl R N)).trans
    ((_root_.dualTensorHomEquiv R (M ⧸ Submodule.torsion R M) N).trans
      quotientHomEquiv)

@[simp] theorem dualTensorHomEquiv_tmul (f : Module.Dual R M) (n : N) (x : M) :
    dualTensorHomEquiv (f ⊗ₜ[R] n) x = f x • n := by
  simp [dualTensorHomEquiv]
  change quotientHomEquiv.symm f ((Submodule.torsion R M).mkQ x) • n = f x • n
  rw [quotientHomEquiv_symm_apply_mkQ]

theorem dualTensorHomEquiv_toLinearMap :
    (dualTensorHomEquiv (R := R) (M := M) (N := N)).toLinearMap =
      _root_.dualTensorHom R M N := by
  apply TensorProduct.ext
  ext f n x
  simp

theorem dualTensorHom_bijective :
    Function.Bijective (_root_.dualTensorHom R M N) := by
  rw [← dualTensorHomEquiv_toLinearMap]
  exact (dualTensorHomEquiv (R := R) (M := M) (N := N)).bijective

end ANNS.TorsionFreeHom
