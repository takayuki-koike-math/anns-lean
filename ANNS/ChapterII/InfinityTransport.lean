module

public import ANNS.ChapterII.InfinityCriteria
public import Mathlib.Algebra.Exact.Basic

/-! # ANNS II.3.72–73. Transport the full sequence along linear comparisons by the exact ladder lemma. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules Localization
variable {X : TopCat.{0}} [T2Space X] {F : SheafOfModules.{0} (Coeff X)}
  {P Q T S : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup T] [AddCommGroup S]
  [Module ℂ P] [Module ℂ Q] [Module ℂ T] [Module ℂ S]
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
set_option maxRecDepth 4096

theorem exact_comparison (q : ℕ) (x : (Hc X q).obj F ≃ₗ[ℂ] P)
    (y : (H X q).obj F ≃ₗ[ℂ] Q) (z : EndH F q ≃ₗ[ℂ] T)
    (f : P →ₗ[ℂ] Q) (g : Q →ₗ[ℂ] T)
    (hf : ∀ a, f (x a) = y ((forgetSupport X q).app F a)) (hg : ∀ b, g (y b) = z (toEnd q b)) :
    Function.Exact f g :=
  Function.Exact.of_ladder_linearEquiv_of_exact
    (f₁₂ := ((forgetSupport X q).app F).hom) (f₂₃ := toEnd (F := F) q) (e₁ := x) (e₂ := y) (e₃ := z)
    (LinearMap.ext hf) (LinearMap.ext hg)
    (fun a ↦ exact_iff _ _ (((proposition_3_72_modules (Coeff X) F).2 q).1) a)

theorem exact_end (q : ℕ) (y : (H X q).obj F ≃ₗ[ℂ] Q)
    (z : EndH F q ≃ₗ[ℂ] T) (w : (Hc X (q+1)).obj F ≃ₗ[ℂ] S)
    (g : Q →ₗ[ℂ] T) (d : T →ₗ[ℂ] S)
    (hg : ∀ b, g (y b) = z (toEnd q b))
    (hd : ∀ c, d (z c) = w (endConnecting q c)) : Function.Exact g d :=
  Function.Exact.of_ladder_linearEquiv_of_exact
    (f₁₂ := toEnd (F := F) q) (f₂₃ := endConnecting (F := F) q) (e₁ := y) (e₂ := z) (e₃ := w)
    (LinearMap.ext hg) (LinearMap.ext hd)
    (fun a ↦ exact_iff _ _ (((proposition_3_72_modules (Coeff X) F).2 q).2.1) a)

theorem exact_compact (q : ℕ) (z : EndH F q ≃ₗ[ℂ] T)
    (w : (Hc X (q+1)).obj F ≃ₗ[ℂ] S) (y : (H X (q+1)).obj F ≃ₗ[ℂ] Q)
    (d : T →ₗ[ℂ] S) (f : S →ₗ[ℂ] Q)
    (hd : ∀ c, d (z c) = w (endConnecting q c))
    (hf : ∀ a, f (w a) = y ((forgetSupport X (q+1)).app F a)) : Function.Exact d f :=
  Function.Exact.of_ladder_linearEquiv_of_exact
    (f₁₂ := endConnecting (F := F) q) (f₂₃ := ((forgetSupport X (q+1)).app F).hom)
    (e₁ := z) (e₂ := w) (e₃ := y)
    (LinearMap.ext hd) (LinearMap.ext hf)
    (fun a ↦ exact_iff _ _ (((proposition_3_72_modules (Coeff X) F).2 q).2.2) a)

theorem injective_comparison (x : (Hc X 0).obj F ≃ₗ[ℂ] P) (y : (H X 0).obj F ≃ₗ[ℂ] Q)
    (f : P →ₗ[ℂ] Q) (hf : ∀ a, f (x a) = y ((forgetSupport X 0).app F a)) :
    Function.Injective f := by
  intro a b h
  obtain ⟨a,rfl⟩ := x.surjective a
  obtain ⟨b,rfl⟩ := x.surjective b
  rw [hf,hf] at h
  exact congrArg x ((ModuleCat.mono_iff_injective _).mp
    (proposition_3_72_modules (Coeff X) F).1 (y.injective h))

end ANNS.ChapterII.LocalDeRham.Diagram
