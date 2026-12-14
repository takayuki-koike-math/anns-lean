module

public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Turning an explicit direct-sum equivalence into an internal decomposition -/

@[expose] public noncomputable section

namespace ANNS.DirectSumRanges

open scoped DirectSum

variable {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable [DecidableEq ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- The ranges of the component maps of a direct-sum equivalence form an internal direct sum. -/
theorem isInternal (e : A ≃ₗ[R] ⨁ i, P i) (f : ∀ i, P i →ₗ[R] A)
    (hf : ∀ i x, e (f i x) = DirectSum.lof R ι P i x) :
    DirectSum.IsInternal (fun i => (f i).range) := by
  have hinj : ∀ i, Function.Injective (f i) := by
    intro i x y h
    have hh := congrArg (fun a => e a i) h
    simpa only [hf, DirectSum.lof_apply] using hh
  let v (i : ι) : P i ≃ₗ[R] (f i).range := LinearEquiv.ofInjective (f i) (hinj i)
  let vSum := DirectSum.congrLinearEquiv v
  have hv : (DirectSum.coeLinearMap (fun i => (f i).range)).comp vSum.toLinearMap =
      e.symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    change (DirectSum.coeLinearMap (fun i => (f i).range))
      (DirectSum.lmap (fun i => (v i).toLinearMap) (DirectSum.lof R ι P i x)) =
        e.symm (DirectSum.lof R ι P i x)
    rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    apply e.injective
    exact (hf i x).trans (e.apply_symm_apply _).symm
  have he : DirectSum.coeLinearMap (fun i => (f i).range) =
      e.symm.toLinearMap.comp vSum.symm.toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := vSum.surjective z
    simpa using LinearMap.congr_fun hv x
  change Function.Bijective (DirectSum.coeLinearMap (fun i => (f i).range))
  rw [he]
  exact e.symm.bijective.comp vSum.symm.bijective

end ANNS.DirectSumRanges
