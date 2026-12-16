module

public import ANNS.ChapterII.InfinityRepresentative

/-! # ANNS II.3.72–73. Exactness on the three concrete cohomologies, including degree zero. -/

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

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


open CompactSequence (outside reverse)
set_option maxRecDepth 4096

open SheafModules.Localization (proposition_3_72_modules exact_iff)

include k in
theorem compact_zero : Function.Injective (D.forget 0) := by
  intro x y e
  obtain ⟨u,rfl⟩ := (D.compactlySupported k 0).surjective x
  obtain ⟨v,rfl⟩ := (D.compactlySupported k 0).surjective y
  rw [← D.forget_comparison,← D.forget_comparison] at e
  apply congrArg (D.compactlySupported k 0)
  apply (ModuleCat.mono_iff_injective _).mp (proposition_3_72_modules (Coeff X) F).1
  exact (D.ordinary k 0).injective e

include k in
theorem germ_zero (q : ℕ) (x : D.Cohomology q) :
    D.germ q x = 0 ↔ ∃ y, D.forget q y = x := by
  obtain ⟨a,rfl⟩ := (D.ordinary k q).surjective x
  rw [← D.germ_compare,LinearEquiv.map_eq_zero_iff]
  have h : toEnd q a = 0 ↔ ∃ b, (forgetSupport X q).app F b = a :=
    exact_iff _ _ (((proposition_3_72_modules (Coeff X) F).2 q).1) a
  rw [h]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(D.forget_comparison k q b).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := (D.compactlySupported k q).surjective y
    exact ⟨b,(D.ordinary k q).injective ((D.forget_comparison k q b).trans hy)⟩

theorem endBoundary_zero (q : ℕ) (x : D.AtInfinity q) :
    D.endBoundary k q x = 0 ↔ ∃ y, D.germ q y = x := by
  obtain ⟨a,rfl⟩ := (D.endCompare k q).surjective x
  rw [endBoundary_compare,LinearEquiv.map_eq_zero_iff]
  have h : endConnecting q a = 0 ↔ ∃ b, toEnd q b = a :=
    exact_iff _ _ (((proposition_3_72_modules (Coeff X) F).2 q).2.1) a
  rw [h]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(D.germ_compare k q b).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := (D.ordinary k q).surjective y
    exact ⟨b,(D.endCompare k q).injective ((D.germ_compare k q b).trans hy)⟩

theorem compact_kernel (q : ℕ) (x : D.CompactCohomology (q+1)) :
    D.forget (q+1) x = 0 ↔ ∃ y, D.endBoundary k q y = x := by
  obtain ⟨a,rfl⟩ := (D.compactlySupported k (q+1)).surjective x
  rw [← D.forget_comparison,LinearEquiv.map_eq_zero_iff]
  have h : (forgetSupport X (q+1)).app F a = 0 ↔ ∃ b, endConnecting q b = a :=
    exact_iff _ _ (((proposition_3_72_modules (Coeff X) F).2 q).2.2) a
  rw [h]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,D.endBoundary_compare k q b⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := (D.endCompare k q).surjective y
    exact ⟨b,(D.compactlySupported k (q+1)).injective
      ((D.endBoundary_compare k q b).symm.trans hy)⟩

end ANNS.ChapterII.LocalDeRham.Diagram
