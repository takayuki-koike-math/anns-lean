module

public import ANNS.ChapterIII.CupOrientedCells

/-! # Recover the incidence involution from algebraic cancellation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory Function
open scoped Simplicial Classical
namespace ANNS.ChapterIII.IntersectionCup
open ANNS.Integral.SimplicialCochains

namespace Incidence

variable {T S : Type} (s : T → S) (w : T → ℤ)

abbrev Fiber (x : S) (a : ℤ) := {t // s t = x ∧ w t = a}

theorem balanced [Fintype T] (hu : ∀ t,w t = 1 ∨ w t = -1)
    (x : S) (h : (∑ t,w t * (if s t = x then 1 else 0)) = 0) :
    Nonempty (Fiber s w x 1 ≃ Fiber s w x (-1)) := by
  have he (t : T) : w t * (if s t = x then 1 else 0) =
      (if s t = x ∧ w t = 1 then (1:ℤ) else 0) -
      (if s t = x ∧ w t = -1 then (1:ℤ) else 0) := by
    rcases hu t with ht|ht <;> by_cases hs : s t = x <;> simp [hs,ht]
  simp_rw [he] at h
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole,sub_eq_zero] at h
  apply Fintype.card_eq.mp
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact_mod_cast h

variable (hu : ∀ t,w t = 1 ∨ w t = -1) (e : ∀ x,Fiber s w x 1 ≃ Fiber s w x (-1))

def mate (t : T) : T :=
  if h : w t = 1 then (e (s t) ⟨t,rfl,h⟩).val
  else ((e (s t)).symm ⟨t,rfl,(hu t).resolve_left h⟩).val

theorem plus (x : S) (t : Fiber s w x 1) : mate s w hu e t.val = (e x t).val := by
  rcases t with ⟨t,rfl,ht⟩
  simp [mate,ht]

theorem minus (x : S) (t : Fiber s w x (-1)) : mate s w hu e t.val = ((e x).symm t).val := by
  rcases t with ⟨t,rfl,ht⟩
  simp [mate,ht]

theorem twice : Involutive (mate s w hu e) := by
  intro t
  rcases hu t with ht|ht
  · rw [plus s w hu e _ ⟨t,rfl,ht⟩,minus,Equiv.symm_apply_apply]
  · rw [minus s w hu e _ ⟨t,rfl,ht⟩,plus,Equiv.apply_symm_apply]

theorem signs (t : T) : s (mate s w hu e t) = s t ∧ w (mate s w hu e t) = - w t := by
  rcases hu t with ht|ht
  · rw [ht,plus s w hu e _ ⟨t,rfl,ht⟩]
    exact (e (s t) ⟨t,rfl,ht⟩).property
  · rw [ht,neg_neg,minus s w hu e _ ⟨t,rfl,ht⟩]
    exact ((e (s t)).symm ⟨t,rfl,ht⟩).property

end Incidence

/-- For unit weights the boundary equation pairs *identical parametrized*
faces, with opposite induced signs, even with repeated faces. -/
theorem pairable_iff_closed {Y : SSet.{0}} {p : ℕ} {T : Type} [Fintype T]
    (σ : T → Y _⦋p⦌) (o : T → ℤ) (ho : ∀ t,o t = 1 ∨ o t = -1) :
    Pairable σ o ↔ NoBoundary (chain σ o) := by
  refine ⟨Pairable.closed,?_⟩
  intro h q he
  subst p
  have hu (t : T × Fin (q+2)) : sign o t = 1 ∨ sign o t = -1 := by
    rcases ho t.1 with ha|ha <;> rcases neg_one_pow_eq_or ℤ t.2.val with hb|hb <;>
      simp [sign,ha,hb]
  have hz : chain (side σ) (sign o) = 0 := (faces_chain σ o).symm.trans (h q rfl)
  have hp (x : Y _⦋q⦌) :
      Nonempty (Incidence.Fiber (side σ) (sign o) x 1 ≃ Incidence.Fiber (side σ) (sign o) x (-1)) := by
    apply Incidence.balanced _ _ hu
    have h' := valueAt_chain (F:=ℤ) (side σ) (sign o) (fun y => if y = x then 1 else 0)
    rw [hz] at h'
    change (functionEquiv _ ℤ q).symm _ 0 = _ at h'
    simpa only [map_zero,zsmul_eq_mul,Int.cast_id] using h'.symm
  let e := fun x => (hp x).some
  exact ⟨⟨Incidence.mate _ _ hu e,Incidence.twice _ _ hu e,
    fun t => (Incidence.signs _ _ hu e t).1,fun t => (Incidence.signs _ _ hu e t).2,ho⟩⟩

end ANNS.ChapterIII.IntersectionCup
