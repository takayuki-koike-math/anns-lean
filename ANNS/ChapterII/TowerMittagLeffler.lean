module

public import ANNS.ChapterII.CechCalculus
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! # ANNS II.3.119. The translated tower and the Mittag-Leffler condition -/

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

abbrev Sec := ∀ n : ℕ, A.obj (op n)
abbrev down (n : ℕ) := (homOfLE (n.le_add_right 1)).op

def ML := (A ⋙ forget _).IsMittagLeffler

def delta : Sec A →+ Sec A where
  toFun x n := x n - A.map (down n) (x (n+1))
  map_zero' := by ext n; simp
  map_add' x y := by
    funext n
    simp only [Pi.add_apply,map_add]
    abel

/-- Translate every transition by a prescribed inhomogeneous term. -/
abbrev translated (b : Sec A) : ℕᵒᵖ ⥤ Type u :=
  Functor.ofOpSequence (X := fun n ↦ ↥(A.obj (op n)))
    (fun n ↦ ↾(fun x ↦ A.map (down n) x + b n))

theorem translated_step (b : Sec A) (n : ℕ) (x : A.obj (op (n+1))) :
    (translated A b).map (down n) x = A.map (down n) x + b n := by
  unfold translated down
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

def value (b : Sec A) {i j : ℕᵒᵖ} (f : i ⟶ j) (x : A.obj i) : A.obj j :=
  (translated A b).map f x

theorem affine (b : Sec A) {i j : ℕᵒᵖ} (f : i ⟶ j) (x y : A.obj i) :
    value A b f x - value A b f y = A.map f (x-y) := by
  unfold value
  obtain ⟨m⟩ := i
  obtain ⟨n⟩ := j
  have h : n ≤ m := leOfHom f.unop
  induction m, h using Nat.le_induction with
  | base =>
    have e : f = 𝟙 _ := Subsingleton.elim _ _
    erw [e,(translated A b).map_id,A.map_id]
    rfl
  | succ m h ih =>
    let g := (homOfLE h).op
    have e : f = down m ≫ g := Subsingleton.elim _ _
    rw [e,Functor.map_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    change (show A.obj (op n) from (translated A b).map g ((translated A b).map (down m) x)) -
      (show A.obj (op n) from (translated A b).map g ((translated A b).map (down m) y)) = _
    erw [ih _ _ g,translated_step,translated_step,add_sub_add_right_eq_sub]
    exact congrArg (A.map g) (map_sub (A.map (down m)).hom x y).symm

theorem translated_ml (h : ML A) (b : Sec A) : (translated A b).IsMittagLeffler := by
  intro j
  obtain ⟨i,f,hf⟩ := h j
  refine ⟨i,f,?_⟩
  rintro k g _ ⟨x,rfl⟩
  change ↥(A.obj i) at x
  let m := op (i.unop ⊔ k.unop)
  let p : m ⟶ i := (homOfLE le_sup_left).op
  let q : m ⟶ k := (homOfLE le_sup_right).op
  let D := translated A b
  let y : A.obj i := D.map p (0 : A.obj m)
  let z : A.obj k := D.map q (0 : A.obj m)
  have e : D.map f y = D.map g z := by
    have a := congrArg D.map (Subsingleton.elim (p ≫ f) (q ≫ g))
    rw [Functor.map_comp,Functor.map_comp] at a
    exact ConcreteCategory.congr_hom a (0 : A.obj m)
  obtain ⟨w,hw⟩ := hf g (show A.map f (x-y) ∈ Set.range ((A ⋙ forget _).map f) from ⟨_,rfl⟩)
  change ↥(A.obj k) at w
  change A.map g w = A.map f (x-y) at hw
  refine ⟨w+z,?_⟩
  change value A b g (w+z) = value A b f x
  apply (sub_left_inj (a := value A b g z)).mp
  change value A b f y = value A b g z at e
  rw [affine,add_sub_cancel_right,hw,← affine A b f, e]

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
