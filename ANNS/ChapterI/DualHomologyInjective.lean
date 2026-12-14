module

public import ANNS.ChapterI.DualHomology
public import Mathlib.Algebra.Category.Grp.Injective

/-! # Dual homology with injective coefficients

The evaluation isomorphism (21) preceding ANNS I.7.22 follows from extension
of maps on submodules. This proof works for arbitrary module sequences and
uses mathlib's proved Baer criterion, including the divisible-group case.
-/

@[expose] public section
noncomputable section

namespace ANNS.DualHomology

variable {R A B C M : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
variable (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)
variable (hM : Module.Baer R M)

include hM

theorem ker_pairing_le_dualBoundaries_of_baer :
    (pairing (M := M) f g hfg).ker ≤ (dualToCycles (M := M) f g hfg).range := by
  intro u hu
  have hz : g.ker ≤ u.1.ker := by
    intro x hx
    exact congr($(show pairing f g hfg u = 0 from hu) (Submodule.Quotient.mk ⟨x,hx⟩))
  let v : g.range →ₗ[R] M := factorOnRange g u.1 hz
  obtain ⟨w,hw⟩ := hM.extension_property g.range.subtype Subtype.val_injective v
  refine ⟨w,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have he := congr($hw (g.rangeRestrict x))
  change w (g x) = u.1 x
  change w (g x) = factorOnRange g u.1 hz (g.rangeRestrict x) at he
  rwa [factorOnRange_apply] at he

theorem iota_injective_of_baer : Function.Injective (iota (M := M) f g hfg) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _
    (ker_pairing_le_dualBoundaries_of_baer f g hfg hM)

theorem iota_surjective_of_baer : Function.Surjective (iota (M := M) f g hfg) := by
  intro φ
  let v : g.ker →ₗ[R] M := φ.comp (toCycles f g hfg).range.mkQ
  obtain ⟨w,hw⟩ := hM.extension_property g.ker.subtype Subtype.val_injective v
  have hwf : (precomp (M := M) f) w = 0 := by
    apply LinearMap.ext
    intro a
    have he := congr($hw (toCycles f g hfg a))
    change w (f a) = 0
    have hz : (toCycles f g hfg).range.mkQ (toCycles f g hfg a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
    change w (f a) = φ ((toCycles f g hfg).range.mkQ (toCycles f g hfg a)) at he
    rwa [hz,map_zero] at he
  refine ⟨Submodule.Quotient.mk ⟨w,hwf⟩,?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
  exact congr($hw x)

def equivalenceOfBaer : Dual (M := M) f g hfg ≃ₗ[R] (Homology f g hfg →ₗ[R] M) :=
  LinearEquiv.ofBijective (iota f g hfg)
    ⟨iota_injective_of_baer f g hfg hM,iota_surjective_of_baer f g hfg hM⟩

/-- Divisible abelian coefficients give the evaluation isomorphism (21). -/
def equivalenceOfDivisible {A B C M : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup M]
    [DivisibleBy M ℤ] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hfg : g.comp f = 0) :
    Dual (M := M) f g hfg ≃ₗ[ℤ] (Homology f g hfg →ₗ[ℤ] M) :=
  equivalenceOfBaer f g hfg (Module.Baer.of_divisible M)

end ANNS.DualHomology
