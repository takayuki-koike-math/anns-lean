module

public import ANNS.ChapterII.FamilyMVNatural

/-! # ANNS II.3.73–74. A version with any complex-linear model of the cohomology of the union. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open CompactMV
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

variable [LocallyCompactSpace X]

variable {G : ℕ → Type} [∀ q, AddCommGroup (G q)] [∀ q, Module ℂ (G q)]
    (t : ∀ q, D.On ⊤ q ≃ₗ[ℂ] G q)
    (e : ∀ (U : Opens X) q, D.On U q →ₗ[ℂ] G q)
    (h : U ⊔ V = ⊤) (b : ∀ q, G q →ₗ[ℂ] D.On (U ⊓ V) (q+1))
    (he : ∀ (U : Opens X) q (x : D.On U q), t q (D.extend le_top q x) = e U q x)
    (hb : ∀ q x, b q (t q x) = D.connecting k h q x)

include he hb in
/-- Exactness in all nonnegative degrees, without categorical biproducts. -/
theorem sequence :
    Function.Injective (fun x : D.On (U ⊓ V) 0 ↦
      (D.extend (inf_le_left : U ⊓ V ≤ U) 0 x,D.extend (inf_le_right : U ⊓ V ≤ V) 0 x)) ∧
    ∀ q : ℕ,
    (∀ (x : D.On U q) (y : D.On V q), e U q x = e V q y ↔
      ∃ a : D.On (U ⊓ V) q, D.extend inf_le_left q a = x ∧ D.extend inf_le_right q a = y) ∧
    (∀ z : G q, b q z = 0 ↔ ∃ x y, e U q x - e V q y = z) ∧
    (∀ a : D.On (U ⊓ V) (q+1), D.extend (inf_le_left : U ⊓ V ≤ U) (q+1) a = 0 ∧
      D.extend (inf_le_right : U ⊓ V ≤ V) (q+1) a = 0 ↔ ∃ z, b q z = a) := by
  constructor
  · intro x y e
    exact D.extend_joint k h x y (congrArg Prod.fst e) (congrArg Prod.snd e)
  intro q
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [← he,← he,(t q).injective.eq_iff,D.extend_match k h]
  · intro z
    obtain ⟨w,rfl⟩ := (t q).surjective z
    rw [hb,D.connecting_zero k h]
    refine exists_congr fun x ↦ exists_congr fun y ↦ ?_
    rw [← he,← he,← map_sub,(t q).injective.eq_iff]
  · intro a
    rw [D.connecting_range k h]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨t q x,hb q x⟩
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := (t q).surjective x
      exact ⟨y,(hb _ _).symm.trans hx⟩

end ANNS.ChapterII.LocalDeRham.Diagram
