module

public import ANNS.ChapterII.LocalDRSupport

/-! # ANNS II.3.65, II.3.73. Identifying supported terms through their restriction maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Weights
variable (w : Weights E P) (v : Weights E Q) (e : LinearOpenPresheaf.Iso P Q)

theorem iso_compact_iff (s : P.obj ⊤) :
    e.component ⊤ s ∈ v.compact ↔ s ∈ w.compact := by
  rw [compact_iff,compact_iff]
  apply exists_congr
  intro K
  rw [← e.natural,map_eq_zero_iff _ (e.component _).injective]

variable {A : Type} [AddCommGroup A] [Module ℂ A] (f : A →ₗ[ℂ] P.obj ⊤)

theorem identify (u : A ≃ₗ[ℂ] v.compact) (h : ∀ x, e.component ⊤ (f x) = (u x).val) :
    Function.Injective f ∧ LinearMap.range f = w.compact := by
  constructor
  · intro x y he
    apply u.injective
    exact Subtype.ext ((h x).symm.trans ((congrArg (e.component ⊤) he).trans (h y)))
  · apply Submodule.ext
    intro s
    rw [← iso_compact_iff w v e s]
    constructor
    · rintro ⟨x,rfl⟩
      rw [h]
      exact (u x).property
    · intro hs
      obtain ⟨x,hx⟩ := u.surjective ⟨_,hs⟩
      exact ⟨x,(e.component ⊤).injective ((h x).trans (congrArg Subtype.val hx))⟩

theorem identify_above [Subsingleton A] [Subsingleton (P.obj ⊤)] :
    Function.Injective f ∧ LinearMap.range f = w.compact := by
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _,Submodule.ext fun s ↦ ?_⟩
  rw [Subsingleton.elim s 0]
  exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)

def ofRange (h : Function.Injective f ∧ LinearMap.range f = w.compact) :
    A ≃ₗ[ℂ] w.compact :=
  (LinearEquiv.ofInjective f h.1).trans (LinearEquiv.ofEq _ _ h.2)

theorem ofRange_val (h : Function.Injective f ∧ LinearMap.range f = w.compact)
    (x : A) : (w.ofRange f h x).val = f x := rfl

end Weights

end ANNS.ChapterII.LocalDeRham
