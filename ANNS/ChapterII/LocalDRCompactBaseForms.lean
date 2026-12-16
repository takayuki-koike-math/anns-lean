module

public import ANNS.ChapterII.SupportChangeCompact
public import ANNS.ChapterII.LocalDRForgetForms

/-! # ANNS II.3.65, II.3.73. On compact bases the derived map and the map on forms are invertible. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules

section
variable (X : TopCat.{0}) [T2Space X] [CompactSpace X]

def onCompact (q : ℕ) : Hc X q ≅ H X q :=
  CategoryTheory.Functor.isoWhiskerRight (compactToOrdinary (Coeff X) q) (toComplex X)

theorem onCompact_hom (q : ℕ) : (onCompact X q).hom = forgetSupport X q := rfl

theorem onCompact_bijective (q : ℕ) (F : SheafOfModules.{0} (Coeff X)) :
    Function.Bijective ((forgetSupport X q).app F) := by
  rw [← onCompact_hom]
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

end

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

variable [CompactSpace M]

theorem compactForms_top (q : ℕ) : Forms.compact A q = ⊤ := by
  apply top_unique
  intro x _
  rw [Forms.mem_compact]
  exact isClosed_closure.isCompact

def onCompactForms (q : ℕ) :
    CompactDeRham c hc A q ≃ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A q :=
  (example_3_73_forms c hc A q).symm.trans
    ((LinearEquiv.ofBijective ((forgetSupport M q).app (flatSheaf c hc A)).hom
      (onCompact_bijective M q (flatSheaf c hc A))).trans (example_3_65_forms c hc A q))

theorem onCompactForms_apply (q : ℕ) (x : CompactDeRham c hc A q) :
    onCompactForms c hc A q x = forgetForms c hc A q x := by
  obtain ⟨y,rfl⟩ := (example_3_73_forms c hc A q).surjective x
  rw [onCompactForms,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact forget_forms c hc A q y

theorem forgetForms_bijective (q : ℕ) : Function.Bijective (forgetForms c hc A q) := by
  have e : (forgetForms c hc A q : CompactDeRham c hc A q → _) =
      (onCompactForms c hc A q : CompactDeRham c hc A q → _) :=
    funext fun x ↦ (onCompactForms_apply c hc A q x).symm
  rw [e]
  exact (onCompactForms c hc A q).bijective

end ANNS.ChapterII.LocalDeRham
