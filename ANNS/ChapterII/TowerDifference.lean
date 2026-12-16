module

public import ANNS.ChapterII.TowerMittagLeffler

/-! # ANNS II.3.119. Solving the countable difference equation under Mittag-Leffler -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

variable (A : ℕᵒᵖ ⥤ AddCommGrpCat.{u})

theorem ml_of_surj (h : ∀ n, Function.Surjective (A.map (down n))) : ML A := by
  apply Functor.isMittagLeffler_of_surjective
  intro i j f
  obtain ⟨m⟩ := i
  obtain ⟨n⟩ := j
  have e : n ≤ m := leOfHom f.unop
  change Function.Surjective (A.map f)
  induction m, e using Nat.le_induction with
  | base =>
    rw [show f = 𝟙 _ from Subsingleton.elim _ _,A.map_id]
    exact Function.surjective_id
  | succ m e ih =>
    let g := (homOfLE e).op
    rw [show f = down m ≫ g from Subsingleton.elim _ _,Functor.map_comp]
    exact (ih g).comp (h m)

theorem ml_section (D : ℕᵒᵖ ⥤ Type u) [∀ i, Nonempty (D.obj i)] (h : D.IsMittagLeffler) :
    ∃ x : ∀ n : ℕ, D.obj (op n), ∀ n, D.map (down n) (x (n+1)) = x n := by
  classical
  let E := D.toEventualRanges
  have h0 : Nonempty (E.obj (op 0)) := D.toEventualRanges_nonempty h _
  choose step hs using fun (n : ℕ) (x : E.obj (op n)) ↦
    D.surjective_toEventualRanges h (down n) x
  let x : ∀ n : ℕ, E.obj (op n) := Nat.rec (Classical.choice h0) step
  refine ⟨fun n ↦ (x n).val,fun n ↦ ?_⟩
  exact congrArg Subtype.val (hs n (x n))

theorem delta_surjective (h : ML A) : Function.Surjective (delta A) := by
  intro b
  let : ∀ i, Nonempty ((translated A b).obj i) := fun i ↦ ⟨(0 : A.obj i)⟩
  obtain ⟨x,hx⟩ := ml_section _ (translated_ml A h b)
  refine ⟨x,?_⟩
  funext n
  have he := hx n
  rw [translated_step] at he
  change (show A.obj (op n) from x n) - A.map (down n) (x (n+1)) = b n
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (b n)]
  exact he.symm

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
