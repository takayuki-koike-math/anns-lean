module

public import Oka.FibreDimensionTest

/-! The locus where a point of a holomorphic section is nonisolated in its fibre is analytic even without properness of the ambient map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

def Isolated (f : X ⟶ Y) (x : X) : Prop :=
  ∀ᶠ z in 𝓝 x, f.base z = f.base x → z = x

variable (s : Y ⟶ X) (h : s ≫ f = 𝟙 Y)

theorem section_left (h : s ≫ f = 𝟙 Y) : Function.LeftInverse f.base s.base :=
  fun y => base_apply h y

theorem section_proper (h : s ≫ f = 𝟙 Y) : IsProperMap s.base :=
  ((section_left s h).isClosedEmbedding f.base.hom.continuous s.base.hom.continuous).isProperMap

theorem section_restricted (h : s ≫ f = 𝟙 Y) :
    ProperInjective f (ProperImage.ideal s (section_proper s h)) := by
  unfold ProperInjective
  rw [ProperImage.locus]
  have b := section_left s h
  let e : Set.range s.base ≃ₜ Y :=
    { toFun := fun t => f.base t.val
      invFun := fun y => ⟨s.base y,mem_range_self _⟩
      left_inv := by
        rintro ⟨x,y,rfl⟩
        exact Subtype.ext (congrArg s.base (b y))
      right_inv := b
      continuous_toFun := f.base.hom.continuous.comp continuous_subtypeVal
      continuous_invFun := s.base.hom.continuous.subtype_mk _ }
  exact ⟨e.isProperMap,fun _ u _ v k => congrArg Subtype.val
    (e.injective (a₁ := ⟨_,u⟩) (a₂ := ⟨_,v⟩) k)⟩

theorem nonisolated_section (h : s ≫ f = 𝟙 Y) :
    AnalyticSubset Y.A {y | ¬ Isolated f (s.base y)} := by
  let P := ProperImage.ideal s (section_proper s h)
  have r := section_restricted s h
  have e : {y | ¬ Isolated f (s.base y)} = large P f := by
    ext y
    have t : s.base y ∈ P.locus := (ProperImage.locus s _).ge (mem_range_self _)
    have a : (¬ Isolated f (s.base y)) ↔ f.base (s.base y) ∈ large P f := r.test t
    rw [section_left s h y] at a
    exact a
  rw [e]
  exact r.analytic
end Oka.Grauert.AnalyticSpace.FibreDimension
