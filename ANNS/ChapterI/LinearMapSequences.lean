module

public import ANNS.ChapterI.DualHomology
public import ANNS.ChapterI.ExtPresentations
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The two short exact sequences associated with a linear map

These are the sequences used in the proof of ANNS Lemma I.5.7.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian

namespace ANNS.LinearMapSequences

universe u
variable {R B C : Type u} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (g : B →ₗ[R] C)

/-- `im g → C → coker g`. -/
def rangeSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk g.range.subtype g.range.mkQ (by
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.2)

/-- Exactness of the image/cokernel sequence. -/
theorem rangeSequence_shortExact : (rangeSequence g).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change g.range.mkQ x = 0 at hx
    exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).mp hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr g.range.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr g.range.mkQ_surjective

/-- `ker g → B → im g`. -/
def kernelSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk g.ker.subtype g.rangeRestrict (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact x.2)

/-- Exactness of the kernel/image sequence. -/
theorem kernelSequence_shortExact : (kernelSequence g).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change g.rangeRestrict x = 0 at hx
    exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr g.ker.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩)

end ANNS.LinearMapSequences

namespace ANNS.ExtPresentation

universe u
variable (R : Type u) [CommRing R] (S : ShortComplex (ModuleCat.{u} R)) (M : ModuleCat.{u} R)

/-- Convert the restriction cokernel on ordinary linear maps into the kernel on Ext¹. -/
noncomputable def linearCokernelEquivExtKernel (hS : S.ShortExact) :
    ((S.X₁ →ₗ[R] M) ⧸ (DualHomology.precomp (M := M) S.f.hom).range) ≃ₗ[R]
      (pullback R S M).ker := by
  refine (Submodule.Quotient.equiv _ _ ModuleCat.homLinearEquiv.symm ?_).trans
    (cokernelEquivExtKernel R S M hS)
  ext φ
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨ModuleCat.ofHom f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.hom.comp S.f.hom, ⟨f.hom, rfl⟩, rfl⟩

end ANNS.ExtPresentation
