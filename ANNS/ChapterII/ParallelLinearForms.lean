module

public import ANNS.ChapterII.ParallelLinearSections
public import ANNS.ChapterII.LocalDRPullForms
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.65, II.3.73, II.3.83. Pullback of forms with parallel linear coefficients and its support bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B C : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N C}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)]
    [DistribMulAction C (Fin s → ℂ)] [SMulCommClass C ℂ (Fin s → ℂ)]
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M} (P : Rect.Hom c d f r s)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


def globalForms (q : ℕ) :
    BundleConnection.Primal.Forms A q →ₗ[ℂ] BundleConnection.Primal.Forms D q :=
  (Open.globalEquiv D q).toLinearMap.comp
    (((diagram P hc hd A D hf).onSections q).comp (Open.globalEquiv A q).symm.toLinearMap)

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem globalForms_apply (q : ℕ) (a : BundleConnection.Primal.Forms A q)
    (x : N) (v : Fin q → TangentSpace 𝓘(ℝ,F) x) :
    (globalForms P hc hd A D hf q a).val x v =
      P.val x (show Fin r → ℂ from a.val (f x) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f x ∘ v)) :=
  P.pull_eval hc hd A D hf (fun _ _ ↦ trivial) ((Open.globalEquiv A q).symm a)
    (show x ∈ (⊤ : Opens N) from trivial) v

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem globalForms_d (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    globalForms P hc hd A D hf (q+1) (FlatPrimalDeRham.d c hc A q a) =
      FlatPrimalDeRham.d d hd D q (globalForms P hc hd A D hf q a) := by
  obtain ⟨b,rfl⟩ := (Open.globalEquiv A q).surjective a
  have e : Open.globalEquiv A (q+1) (NativeOpenFlat.d c hc A ⊤ q b) =
      FlatPrimalDeRham.d c hc A q (Open.globalEquiv A q b) :=
    Open.globalEquiv_d A (c.nativePrimalConnection hc A) b
  rw [← e]
  simp only [globalForms,LinearMap.comp_apply,LinearEquiv.coe_coe]
  exact (congrArg (Open.globalEquiv D (q+1))
    ((diagram P hc hd A D hf).comm_top q b)).trans
      (Open.globalEquiv_d D (d.nativePrimalConnection hd D)
        ((diagram P hc hd A D hf).onSections q b))

theorem global_support (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    closure {x : N | (globalForms P hc hd A D hf q a).val x ≠ 0} ⊆
      f ⁻¹' closure {x : M | a.val x ≠ 0} := by
  let s := (Open.globalEquiv A q).symm a
  let t := (diagram P hc hd A D hf).onSections q s
  have e : (Forms.weights D q).support t ⊆ f ⁻¹' (Forms.weights A q).support s :=
    (diagram P hc hd A D hf).support q s
  rwa [Forms.support_eq,Forms.support_eq] at e

end ANNS.ChapterII.LocalDeRham.LinearPull
