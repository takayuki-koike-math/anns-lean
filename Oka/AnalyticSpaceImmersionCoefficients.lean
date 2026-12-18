module

public import Oka.AnalyticSpaceUnitClosed
public import Oka.AnalyticSpaceBaseLinear

/-! Evaluation on the unique point over an image point of a closed immersion, for arbitrary module coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf Oka.Grauert.AnalyticSpace
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.ClosedImmersion
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open BaseChange ComplexStalk StalkModule
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (h : ClosedImmersion k) (z : Z)
variable (P : SheafOfModules.{0} Y.R) (Q : SheafOfModules.{0} Z.R)

include h in
theorem finite : FiniteOver k.base :=
  UnitMap.finite_of_injective k h.proper h.closed.injective

def evaluate (k : Z ⟶ Y) (z : Z) (Q : SheafOfModules.{0} Z.R) : G Y.scalars (push k.lift.σ Q) (k.base z) →ₗ[ℂ] G Z.scalars Q z :=
  LinearMap.proj (⟨z,rfl⟩ : Fiber k.base (k.base z)) ∘ₗ
    FibreStalk.toFibre k.lift.σ Y.scalars Z.scalars Q (RingHom.ext k.constants) (k.base z)

include h in
theorem evaluate_bijective : Function.Bijective (evaluate k z Q) := by
  constructor
  · intro v w e
    apply FibreStalk.injective k.lift.σ Y.scalars Z.scalars Q (RingHom.ext k.constants)
      h.finite (k.base z)
    funext t
    obtain rfl : t = ⟨z,rfl⟩ := Subtype.ext (h.closed.injective t.property)
    exact e
  · intro x
    let t : Fiber k.base (k.base z) := ⟨z,rfl⟩
    let y : G Z.scalars Q t.val := x
    obtain ⟨u,r⟩ := FibreStalk.surjective k.lift.σ Y.scalars Z.scalars Q
      (RingHom.ext k.constants) h.finite (k.base z) (Pi.single t y)
    have e := congrFun r t
    rw [Pi.single_eq_same] at e
    exact ⟨u,e⟩

def stalkEquiv (h : ClosedImmersion k) (z : Z) (Q : SheafOfModules.{0} Z.R) :
    G Y.scalars (push k.lift.σ Q) (k.base z) ≃ₗ[ℂ] G Z.scalars Q z :=
  LinearEquiv.ofBijective _ (h.evaluate_bijective z Q)

theorem stalk_apply (v : P ⟶ push k.lift.σ Q) (x : G Y.scalars P (k.base z)) :
    h.stalkEquiv z Q (morph Y.scalars (k.base z) v x) = stalkLinear k z v x := by
  obtain ⟨U,_,e,t,rfl⟩ := repr x (show k.base z ∈ (⊤ : Opens Y) from trivial)
  change FibreStalk.toFibre k.lift.σ Y.scalars Z.scalars Q (RingHom.ext k.constants) (k.base z)
    (morph _ _ v _) ⟨z,rfl⟩ = Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z v _
  rw [morph_germ,FibreStalk.germ_formula,Ringed.on_germ]
  rfl
end Oka.Grauert.AnalyticSpace.ClosedImmersion
