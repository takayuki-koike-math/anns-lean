module

public import ANNS.ChapterI.ExtPresentations
public import ANNS.ChapterI.PrincipalTor

/-! # Ext¹ of a principal quotient

The cyclic calculation in Appendix I.5.6, generalized from `ℤ` to any
commutative ring and any non-zero-divisor.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ANNS.PrincipalQuotient

universe u
variable {R : Type u} [CommRing R] (r : R)

/-- Evaluation at one identifies an endomorphism of the rank-one free module with a scalar. -/
def endEquiv : (ModuleCat.of R R ⟶ ModuleCat.of R R) ≃ₗ[R] R :=
  ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)

/-- Restricting along multiplication by `r` has image `(r)` under evaluation at one. -/
theorem restriction_range :
    Submodule.map (endEquiv (R := R)).toLinearMap
      (ExtPresentation.restriction R (presentation r) (ModuleCat.of R R)).range =
        Ideal.span {r} := by
  ext a
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    change ModuleCat.of R R ⟶ ModuleCat.of R R at f
    apply Ideal.mem_span_singleton.mpr
    refine ⟨f.hom 1, ?_⟩
    change f.hom (r * 1) = r * f.hom 1
    exact f.hom.map_smul r 1
  · intro ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨_, ⟨ModuleCat.ofHom (LinearMap.mulRight R b), rfl⟩, ?_⟩
    change (r * 1) * b = r * b
    simp

/-- The cyclic Ext¹ calculation, as an actual linear isomorphism. -/
def extOneEquiv (hr : r ∈ nonZeroDivisors R) :
    Ext (ModuleCat.of R (R ⧸ Ideal.span {r})) (ModuleCat.of R R) 1 ≃ₗ[R]
      R ⧸ Ideal.span {r} := by
  have : Projective (presentation r).X₂ := inferInstanceAs (Projective (ModuleCat.of R R))
  exact (ExtPresentation.extOneEquivCokernel R (presentation r) (ModuleCat.of R R)
    (presentation_shortExact r hr)).trans
    (Submodule.Quotient.equiv _ _ (endEquiv (R := R)) (restriction_range r))

end ANNS.PrincipalQuotient
