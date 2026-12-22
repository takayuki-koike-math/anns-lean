module

public import Oka.HyperTermDisk

/-! The entire adjacent two-step window of an identity disk is acyclic. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 148000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {i j : ℤ} (W : Adjacent i j) (X : C)

theorem Adjacent.active_left : active W.a W.c j :=
  let v := (W.tgt j).mpr rfl
  ⟨v.1,v.2.trans_le W.right⟩

theorem Adjacent.active_right : active W.a W.c i :=
  let v := (W.src i).mpr rfl
  ⟨W.left.trans v.1,v.2⟩

theorem Adjacent.off {k : ℤ} (v : k ≠ i) (u : k ≠ j) : ¬active W.a W.c k := by
  intro e
  rcases lt_or_ge ((-k : ℤ) : EInt) W.b with z|z
  · exact u ((W.tgt k).mp ⟨e.1,z⟩)
  · exact v ((W.src k).mp ⟨z,e.2⟩)

abbrev diskBand := interval (disk W.succ X).obj W.a W.c

theorem disk_invertible : IsIso ((diskBand W X).d i j) := by
  change IsIso (into (disk W.succ X).obj _ _ _ ≫
    (disk W.succ X).obj.d i j ≫ onto (disk W.succ X).obj _ _ _)
  rw [disk_d]
  exact inferInstanceAs (IsIso ((termIso (disk W.succ X).obj W.active_right).hom ≫
    ((sourceIso W.succ X).hom ≫ (targetIso W.succ X).inv) ≫
    (termIso (disk W.succ X).obj W.active_left).inv))

theorem disk_acyclic : (diskBand W X).Acyclic := by
  have h : (ComplexShape.up ℤ).Rel i j := W.succ
  let _ := disk_invertible W X
  intro k
  by_cases g : k = i
  · subst k
    apply ((diskBand W X).exactAt_iff' _ i j rfl (ComplexShape.next_eq' _ h)).mpr
    apply (ShortComplex.exact_iff_mono _ ?_).mpr
    · exact inferInstanceAs (Mono ((diskBand W X).d i j))
    · rw [← cancel_mono ((diskBand W X).d i j),zero_comp]
      exact (diskBand W X).d_comp_d ((ComplexShape.up ℤ).prev i) i j
  by_cases m : k = j
  · subst k
    apply ((diskBand W X).exactAt_iff' i j _ (ComplexShape.prev_eq' _ h) rfl).mpr
    apply (ShortComplex.exact_iff_epi _ ?_).mpr
    · exact inferInstanceAs (Epi ((diskBand W X).d i j))
    · rw [← cancel_epi ((diskBand W X).d i j),comp_zero]
      exact (diskBand W X).d_comp_d i j ((ComplexShape.up ℤ).next j)
  exact ExactAt.of_isZero (off_zero (disk W.succ X).obj (W.off g m))
end Oka.Grauert.Hyper.Terms
