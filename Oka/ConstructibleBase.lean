module

public import Oka.ConstructibleProfiles

/-! The full set of values on a fibre is preserved by arbitrary base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension PrincipalParts BaseChange
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
variable {M : SheafOfModules.{0} X.R} {w : W} {n k : ℕ}
variable (u : IsPullback j g f i)
include u

theorem values_cartesian {α : Type} (H : X → α) (S : Set X) (z : Z) :
    values g (j.base ⁻¹' S) (H ∘ j.base) z = values f S H (i.base z) := by
  ext b
  constructor
  · rintro ⟨w,⟨t,e⟩,rfl⟩
    exact ⟨j.base w,⟨t,(base_apply u.w w).trans (congrArg i.base e)⟩,rfl⟩
  rintro ⟨x,⟨t,e⟩,rfl⟩
  obtain ⟨w,p,q⟩ := BaseChange.pair u x z e
  exact ⟨w,⟨show j.base w ∈ S from p.symm ▸ t,q⟩,congrArg H p⟩

theorem profiles_cartesian (m : Coherent X.R M) (z : Z) :
    valuesOn g ((pull j).obj M) z = valuesOn f M (i.base z) := by
  have e : relativeLength g ((pull j).obj M) = relativeLength f M ∘ j.base :=
    funext (relative_cartesian u m)
  rw [valuesOn,support_pull j m.1,e]
  exact values_cartesian u _ _ z
end Oka.Grauert.AnalyticSpace.Constructible
