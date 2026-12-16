module

public import ANNS.ChapterII.FamilyMVCompare
public import ANNS.ChapterII.SupportChangeElements

/-! # ANNS II.3.73–74. Exactness for cocycle classes, with extension U minus extension V. -/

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

open Elementwise
variable (h : U ⊔ V = ⊤)

include h k in
theorem extend_joint (x y : D.On (U ⊓ V) 0)
    (hu : D.extend (inf_le_left : U ⊓ V ≤ U) 0 x = D.extend inf_le_left 0 y)
    (hv : D.extend (inf_le_right : U ⊓ V ≤ V) 0 x = D.extend inf_le_right 0 y) : x = y := by
  obtain ⟨a,rfl⟩ := (D.relativeAdd k _ 0).surjective x
  obtain ⟨b,rfl⟩ := (D.relativeAdd k _ 0).surjective y
  rw [← D.extend_relative,← D.extend_relative,AddEquiv.apply_eq_iff_eq] at hu hv
  apply congrArg
  apply (AddCommGrpCat.mono_iff_injective _).mp (proposition_3_74 (Coeff X) F h).1
  unfold CompactMV.left
  rw [Elementwise.lift,Elementwise.lift,hu,hv]

include h k in
theorem extend_match (q : ℕ) (x : D.On U q) (y : D.On V q) :
    D.extend (le_top : U ≤ ⊤) q x = D.extend (le_top : V ≤ ⊤) q y ↔
    ∃ z : D.On (U ⊓ V) q, D.extend inf_le_left q z = x ∧ D.extend inf_le_right q z = y := by
  obtain ⟨u,rfl⟩ := (D.relativeAdd k _ q).surjective x
  obtain ⟨v,rfl⟩ := (D.relativeAdd k _ q).surjective y
  have e := (proposition_3_74 (Coeff X) F h).2 q
  rw [← D.extend_relative,← D.extend_relative,AddEquiv.apply_eq_iff_eq]
  refine (Elementwise.match_iff _ _ _ _ e.1 u v).trans ?_
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨D.relativeAdd k _ _ z,(D.extend_relative k _ _ _).symm,
      (D.extend_relative k _ _ _).symm⟩
  · rintro ⟨z,h₁,h₂⟩
    obtain ⟨a,rfl⟩ := (D.relativeAdd k _ q).surjective z
    rw [← D.extend_relative,AddEquiv.apply_eq_iff_eq] at h₁ h₂
    exact ⟨a,h₁,h₂⟩

theorem connecting_zero (q : ℕ) (z : D.On ⊤ q) :
    D.connecting k h q z = 0 ↔
      ∃ (x : D.On U q) (y : D.On V q), D.extend le_top q x - D.extend le_top q y = z := by
  obtain ⟨a,rfl⟩ := (D.relativeAdd k _ q).surjective z
  rw [connecting_apply,AddEquiv.map_eq_zero_iff]
  have e := (proposition_3_74 (Coeff X) F h).2 q
  refine (Elementwise.difference_iff _ _ _ e.2.1 a).trans ?_
  constructor
  · rintro ⟨x,y,rfl⟩
    refine ⟨D.relativeAdd k _ _ x,D.relativeAdd k _ _ y,?_⟩
    rw [← D.extend_relative,← D.extend_relative,map_sub]
  · rintro ⟨x,y,he⟩
    obtain ⟨u,rfl⟩ := (D.relativeAdd k _ q).surjective x
    obtain ⟨v,rfl⟩ := (D.relativeAdd k _ q).surjective y
    rw [← D.extend_relative,← D.extend_relative,← map_sub,AddEquiv.apply_eq_iff_eq] at he
    exact ⟨u,v,he⟩

theorem connecting_range (q : ℕ) (z : D.On (U ⊓ V) (q+1)) :
    D.extend (inf_le_left : U ⊓ V ≤ U) (q+1) z = 0 ∧
    D.extend (inf_le_right : U ⊓ V ≤ V) (q+1) z = 0 ↔
      ∃ x : D.On ⊤ q, D.connecting k h q x = z := by
  obtain ⟨a,rfl⟩ := (D.relativeAdd k _ (q+1)).surjective z
  rw [← D.extend_relative,← D.extend_relative,AddEquiv.map_eq_zero_iff,AddEquiv.map_eq_zero_iff]
  have e := (proposition_3_74 (Coeff X) F h).2 q
  refine (Elementwise.kernel_iff _ _ _ e.2.2 a).trans ?_
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,D.connecting_apply k h q x⟩
  · rintro ⟨x,he⟩
    obtain ⟨b,rfl⟩ := (D.relativeAdd k _ q).surjective x
    rw [connecting_apply,AddEquiv.apply_eq_iff_eq] at he
    exact ⟨b,he⟩

end ANNS.ChapterII.LocalDeRham.Diagram
