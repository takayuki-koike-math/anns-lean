module

public import ANNS.ChapterIII.CechFrechetLifts

/-! # ANNS III.2.161, (218). Closed systems of linear equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.CechLadder

open Set
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

structure Condition (P : Y → Prop) : Prop where
  zero : P 0
  add : ∀ x y, P x → P y → P (x+y)
  smul : ∀ a : ℂ, ∀ x, P x → P (a • x)
  closed : IsClosed {x | P x}

namespace Condition

variable {P Q : Y → Prop}

def space (h : Condition P) : Submodule ℂ Y where
  carrier := {x | P x}
  zero_mem' := h.zero
  add_mem' := h.add _ _
  smul_mem' a _ := h.smul a _

theorem and (h : Condition P) (k : Condition Q) : Condition (fun x => P x ∧ Q x) :=
  ⟨⟨h.zero,k.zero⟩,fun x y u v => ⟨h.add x y u.1 v.1,k.add x y u.2 v.2⟩,
    fun a x u => ⟨h.smul a x u.1,k.smul a x u.2⟩,h.closed.inter k.closed⟩

theorem all {ι : Sort*} {A : ι → Y → Prop} (h : ∀ i, Condition (A i)) :
    Condition (fun x => ∀ i, A i x) := by
  refine ⟨fun i => (h i).zero,
    fun x y a b i => (h i).add x y (a i) (b i),
    fun a x u i => (h i).smul a x (u i),?_⟩
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun i => (h i).closed

theorem iff (h : Condition P) (e : ∀ x, P x ↔ Q x) : Condition Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem eq {M : Type} [AddCommGroup M] [Module ℂ M]
    (f g : Y →ₗ[ℂ] M) (h : IsClosed {x | f x = g x}) :
    Condition (fun x => f x = g x) :=
  ⟨by rw [map_zero,map_zero],fun x y a b => by rw [map_add,map_add,a,b],
    fun a x u => by rw [map_smul,map_smul,u],h⟩

end Condition

end ANNS.ChapterIII.CechLadder
