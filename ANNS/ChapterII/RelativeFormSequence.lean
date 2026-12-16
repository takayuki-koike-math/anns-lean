module

public import ANNS.ChapterII.RelativeForms
public import ANNS.ChapterII.FamilyMVSequence

/-! # ANNS II.3.73–74. The full compact support sequence for flat forms. -/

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

theorem proposition_3_74_forms (h : U ⊔ V = ⊤) :
    Function.Injective (fun x : HdR c hc A (U ⊓ V) 0 ↦
      ((forms c hc A).extend (inf_le_left : U ⊓ V ≤ U) 0 x,
        (forms c hc A).extend (inf_le_right : U ⊓ V ≤ V) 0 x)) ∧
    ∀ q : ℕ,
    (∀ (x : HdR c hc A U q) (y : HdR c hc A V q),
      extendForms c hc A U q x = extendForms c hc A V q y ↔
      ∃ a : HdR c hc A (U ⊓ V) q, (forms c hc A).extend inf_le_left q a = x ∧
        (forms c hc A).extend inf_le_right q a = y) ∧
    (∀ z : CompactDeRham c hc A q, formsBoundary c hc A h q z = 0 ↔
      ∃ (x : HdR c hc A U q) (y : HdR c hc A V q),
        extendForms c hc A U q x - extendForms c hc A V q y = z) ∧
    (∀ a : HdR c hc A (U ⊓ V) (q+1),
      (forms c hc A).extend (inf_le_left : U ⊓ V ≤ U) (q+1) a = 0 ∧
      (forms c hc A).extend (inf_le_right : U ⊓ V ≤ V) (q+1) a = 0 ↔
      ∃ z, formsBoundary c hc A h q z = a) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (forms c hc A).sequence (G := fun q ↦ CompactDeRham c hc A q)
    (forms_resolution c hc A) (topForms c hc A) (extendForms c hc A) h
    (formsBoundary c hc A h) (topForms_extend c hc A) (formsBoundary_top c hc A h)

end Relative

end ANNS.ChapterII.LocalDeRham
