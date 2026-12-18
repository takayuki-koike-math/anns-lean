module

public import Oka.PrincipalPartsCross
public import Oka.PrincipalPartsBase

/-! The sheaf of principal parts commutes with arbitrary analytic base change. The resulting fibre tests are set-theoretically cartesian. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
variable {M : SheafOfModules.{0} X.R} {w : W} {n k : ℕ}

def changeIso (u : IsPullback j g f i) (m : Coherent X.R M) (n : ℕ) :
    (pull j).obj (parts f M n) ≅ parts g ((pull j).obj M) n :=
  let A := FibreProduct.square f f
  let B := FibreProduct.square g g
  let e := FibreProduct.pair_left f f (𝟙 X) (𝟙 X) rfl
  let e' := FibreProduct.pair_right f f (𝟙 X) (𝟙 X) rfl
  let d := FibreProduct.pair_left g g (𝟙 W) (𝟙 W) rfl
  let d' := FibreProduct.pair_right g g (𝟙 W) (𝟙 W) rfl
  family_change (cross_square u A B) e d (cross_section u A B e d e' d')
    (coherent_pull (FibreProduct.right f f) m) (second_coeff u A B M) n

theorem increasing_pull (u : IsPullback j g f i) (m : Coherent X.R M)
    (P : (ℕ → ℕ) → Prop) (p : Monotone P) :
    AnalyticSubset W.A (j.base ⁻¹' {x | P (relativeLength f M x)}) ∧
      j.base ⁻¹' {x | P (relativeLength f M x)} =
        {w | P (relativeLength g ((pull j).obj M) w)} := by
  rw [← relative_pull u m P]
  exact ⟨(relative_profile g (coherent_pull j m)).increasing P p,rfl⟩
end Oka.Grauert.AnalyticSpace.PrincipalParts
