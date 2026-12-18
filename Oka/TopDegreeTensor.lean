module

public import Oka.TopDegreeExact

/-! Right exactness in the coefficient variable for both pullback and tensoring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open StalkModule Tensor BaseChange
attribute [local instance] Projection.additive Projection.pull_additive

theorem pull_exact (f : X ⟶ Y) (C : ShortComplex (SheafOfModules.{0} Y.R))
    (e : C.Exact) [Epi C.g] : (C.map (pull f)).Exact ∧ Epi ((C.map (pull f)).g) := by
  refine ⟨ShortComplex.exact_of_g_is_cokernel _ ?_,(pull f).map_epi C.g⟩
  exact CokernelCofork.mapIsColimit _ e.gIsCokernel (pull f)

theorem tensor_epi (P : SheafOfModules.{0} X.R)
    (C : ShortComplex (SheafOfModules.{0} X.R)) [Epi C.g] :
    Epi (C.map (Tensor.right P)).g := Tensor.map_epi C.g (𝟙 P)

theorem tensor_exact (P : SheafOfModules.{0} X.R)
    (C : ShortComplex (SheafOfModules.{0} X.R)) (h : C.Exact) [Epi C.g] : (C.map (Tensor.right P)).Exact := by
  apply TraceReduction.exact_of_stalk X.scalars
  intro x
  have e : Function.Exact (mapAt C.f (𝟙 P) x) (mapAt C.g (𝟙 P) x) := by
    let _ := ring X.T x
    let _ := structureAt X.scalars P x
    let _ := structureAt X.scalars C.X₁ x
    let _ := structureAt X.scalars C.X₂ x
    let _ := structureAt X.scalars C.X₃ x
    have hl := rTensor_exact (f := homAt C.f x) (g := homAt C.g x) (G X.scalars P x)
      (ComplexStalk.exact X.scalars x h) (onto X.scalars x C.g)
    unfold mapAt
    rw [homAt_id]
    exact hl
  intro y
  change G X.scalars (obj C.X₂ P) x at y
  obtain ⟨z,rfl⟩ := (stalkEquiv C.X₂ P x).surjective y
  constructor
  · intro t
    change morph X.scalars x (Tensor.map C.g (𝟙 P)) _ = 0 at t
    rw [Tensor.natural, map_eq_zero_iff _ (stalkEquiv C.X₃ P x).injective] at t
    obtain ⟨a,rfl⟩ := (e _).mp t
    exact ⟨_,Tensor.natural _ _ _ a⟩
  · rintro ⟨w,hw⟩
    rw [← hw]
    exact zero_morph X.scalars (C.map (Tensor.right P)).zero w
end Oka.Grauert.AnalyticSpace.TopDegree
