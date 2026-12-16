module

public import ANNS.ChapterII.FamilyMVNatural
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.73–74. Compactly supported flat forms on opens, with their actual zero extensions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open CompactMV
namespace Relative

variable {U V : Opens M}


abbrev HdR (U : Opens M) (q : ℕ) := (forms c hc A).On U q

theorem forms_support (U : Opens M) (q : ℕ) (s : Open.Space A ⊤ q) :
    s ∈ (forms c hc A).Term (withinOpen U) q ↔
      IsCompact (closure {x | s.val x ≠ 0}) ∧ closure {x | s.val x ≠ 0} ⊆ U := by
  change (Forms.weights A q).support s ∈ (withinOpen U).sets ↔ _
  rw [Forms.support_eq]
  rfl

def sheafForms (U : Opens M) (q : ℕ) :
    (Hs (withinOpen U) q).obj (flatSheaf c hc A) ≃ₗ[ℂ] HdR c hc A U q :=
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  (forms c hc A).relative (forms_resolution c hc A) U q

def topForms (q : ℕ) : HdR c hc A ⊤ q ≃ₗ[ℂ] CompactDeRham c hc A q :=
  (LinearEquiv.ofBijective ((forms c hc A).extendTop ⊤ q)
    ((forms c hc A).extendTop_bijective q)).trans (compactFormComparison c hc A q)

def extendForms (U : Opens M) (q : ℕ) : HdR c hc A U q →ₗ[ℂ] CompactDeRham c hc A q :=
  (compactFormComparison c hc A q).toLinearMap.comp ((forms c hc A).extendTop U q)

def formsBoundary (h : U ⊔ V = ⊤) (q : ℕ) :
    CompactDeRham c hc A q →ₗ[ℂ] HdR c hc A (U ⊓ V) (q+1) :=
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  ((forms c hc A).boundary (forms_resolution c hc A) h q).comp
    (topForms c hc A q).symm.toLinearMap

theorem topForms_extend (U : Opens M) (q : ℕ) (x : HdR c hc A U q) :
    topForms c hc A q ((forms c hc A).extend le_top q x) =
      extendForms c hc A U q x :=
  congrArg (compactFormComparison c hc A q) ((forms c hc A).extendTop_extend le_top q x)

theorem formsBoundary_top [LocallyCompactSpace M] (h : U ⊔ V = ⊤) (q : ℕ) (x : HdR c hc A ⊤ q) :
    formsBoundary c hc A h q (topForms c hc A q x) =
      (forms c hc A).connecting (forms_resolution c hc A) h q x := by
  rw [formsBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

end Relative

end ANNS.ChapterII.LocalDeRham
