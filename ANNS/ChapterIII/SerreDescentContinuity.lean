module

public import ANNS.ChapterIII.SerreCyclesLifts

/-! # ANNS III.2.132. Testing continuity of maps into strong duals of quotients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4400
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

open ANNS.QuotientDual
variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
variable {T : Type} [TopologicalSpace T]

theorem continuous_of_pullback (S : Submodule ℂ E) (b : BoundedLifts S)
    (f : T → StrongDual ℂ (E ⧸ S))
    (h : Continuous fun x => (f x).comp S.mkQL) : Continuous f := by
  let a : T → annihilator S := fun x => ⟨(f x).comp S.mkQL,by
    change ((f x).comp S.mkQL).comp S.subtypeL = 0
    apply ContinuousLinearMap.ext
    intro y
    have e : S.mkQL y.val = 0 := (Submodule.Quotient.mk_eq_zero S).mpr y.property
    change f x (S.mkQL y.val) = 0
    rw [e,map_zero]⟩
  have eq : f = descend S ∘ a := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := S.mkQ_surjective y
    rfl
  rw [eq]
  exact (continuous_descend S b).comp (Continuous.subtype_mk h _)

end ANNS.ChapterIII.SupportDuality
