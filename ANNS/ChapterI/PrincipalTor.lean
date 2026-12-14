module

public import ANNS.ChapterI.TwoTermResolution
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic

/-! # ANNS I.5.5: Tor for a quotient by a non-zero-divisor

Following Appendix p. 816, we use the actual free resolution
`0 → R --(r·)→ R → R/(r) → 0`. The exported Tor is mathlib's `Tor'`,
which derives tensor product in its first argument, exactly as in ANNS.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace ANNS.PrincipalQuotient

universe u
variable {R : Type u} [CommRing R] (r : R)

/-- The quotient presentation used in I.5.5 and in cyclic Ext computations. -/
def presentation : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (LinearMap.mulLeft R r) (Ideal.span {r}).mkQ (by
    apply LinearMap.ext
    intro x
    change Submodule.Quotient.mk (r * x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩))

/-- Multiplication by a non-zero-divisor gives a short exact quotient presentation. -/
theorem presentation_shortExact (hr : r ∈ nonZeroDivisors R) :
    (presentation r).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (Ideal.span {r}).mkQ x = 0 at hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp hx)
    exact ⟨a, ha.symm⟩
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (LinearMap.mulLeft R r)
    intro x y hxy
    change r * x = r * y at hxy
    apply sub_eq_zero.mp
    exact (mem_nonZeroDivisors_iff_left.mp hr) (x - y) (by rw [mul_sub, hxy, sub_self])
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact (Ideal.span {r}).mkQ_surjective

variable (A : Type u) [AddCommGroup A] [Module R A]

/-- The tensor unit isomorphism intertwines multiplication by `r`. -/
theorem tensor_mul_commutes :
    (TensorProduct.lid R A).toLinearMap.comp ((LinearMap.mulLeft R r).rTensor A) =
      (LinearMap.lsmul R A r).comp (TensorProduct.lid R A).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro a
  simpa [mul_smul] using (smul_comm r x a)

/-- The kernel after tensoring is exactly the elements killed by `r`. -/
def tensorKernelEquiv :
    LinearMap.ker ((LinearMap.mulLeft R r).rTensor A) ≃ₗ[R] Submodule.torsionBy R A r := by
  have hcomm (z : TensorProduct R R A) :
      TensorProduct.lid R A ((LinearMap.mulLeft R r).rTensor A z) =
        r • TensorProduct.lid R A z := congr($(tensor_mul_commutes r A) z)
  apply LinearEquiv.ofSubmodules (TensorProduct.lid R A)
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    change r • TensorProduct.lid R A z = 0
    rw [← hcomm, show (LinearMap.mulLeft R r).rTensor A z = 0 from hz, map_zero]
  · intro ha
    refine ⟨(TensorProduct.lid R A).symm a, ?_, (TensorProduct.lid R A).apply_symm_apply a⟩
    apply (TensorProduct.lid R A).injective
    rw [hcomm, map_zero, LinearEquiv.apply_symm_apply]
    exact ha

end ANNS.PrincipalQuotient

namespace ANNS.ChapterI

universe u
variable {R : Type u} [CommRing R] (r : R) (A : Type u) [AddCommGroup A] [Module R A]

/-- I.5.5: `Tor₁(R/(r), A) ≃ {a | r • a = 0}`, computed with the Appendix's
two-term free resolution and mathlib's first-argument-derived tensor functor. -/
noncomputable def miniExercise_5_5 (hr : r ∈ nonZeroDivisors R) :
    ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (R ⧸ Ideal.span {r}))).obj (ModuleCat.of R A)
      ≃ₗ[R] Submodule.torsionBy R A r := by
  have : Projective (PrincipalQuotient.presentation r).X₁ :=
    inferInstanceAs (Projective (ModuleCat.of R R))
  have : Projective (PrincipalQuotient.presentation r).X₂ :=
    inferInstanceAs (Projective (ModuleCat.of R R))
  let e := TwoTermResolution.firstLeftDerivedIsoKernel (PrincipalQuotient.presentation r)
    ((tensoringRight (ModuleCat R)).obj (ModuleCat.of R A))
    (PrincipalQuotient.presentation_shortExact r hr)
  exact (e ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv.trans
    (PrincipalQuotient.tensorKernelEquiv r A)

end ANNS.ChapterI
