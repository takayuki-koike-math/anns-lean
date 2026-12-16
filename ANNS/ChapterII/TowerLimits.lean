module

public import ANNS.ChapterII.TowerDifference
public import ANNS.ChapterII.DerivedDimensionShift

/-! # ANNS II.3.119. Lifting elements to the projective limit -/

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

variable {A B : ℕᵒᵖ ⥤ AddCommGrpCat.{u}}

def evaluate (x : ↥(limit A)) : Sec A := fun n ↦ limit.π A (op n) x

theorem evaluate_zero (x : ↥(limit A)) : delta A (evaluate x) = 0 := by
  funext n
  exact sub_eq_zero.mpr (ConcreteCategory.congr_hom (limit.w A (down n)) x).symm

theorem realize (x : Sec A) (h : delta A x = 0) :
    ∃ z : ↥(limit A), evaluate z = x := by
  have step (n : ℕ) : A.map (down n) (x (n+1)) = x n :=
    (sub_eq_zero.mp (congrFun h n)).symm
  let D := (CategoryTheory.forget AddCommGrpCat.{u}).mapCone (limit.cone A)
  have H : IsLimit D := isLimitOfPreserves _ (limit.isLimit _)
  have sec : (fun i : ℕᵒᵖ ↦ x i.unop) ∈ (A ⋙ forget _).sections := by
    intro i j f
    obtain ⟨m⟩ := i
    obtain ⟨n⟩ := j
    have e : n ≤ m := leOfHom f.unop
    change A.map f (x m) = x n
    induction m, e using Nat.le_induction with
    | base =>
      rw [show f = 𝟙 _ from Subsingleton.elim _ _,A.map_id]
      rfl
    | succ m e ih =>
      let g := (homOfLE e).op
      rw [show f = down m ≫ g from Subsingleton.elim _ _,A.map_comp,
        ConcreteCategory.comp_apply,step]
      exact ih g
  obtain ⟨z,hz⟩ := (Types.isLimitEquivSections H).surjective ⟨_,sec⟩
  exact ⟨z,funext fun n ↦ congrArg (fun v ↦ v.val (op n)) hz⟩

def pointwise (f : A ⟶ B) : Sec A →+ Sec B where
  toFun x n := f.app (op n) (x n)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem naturality (f : A ⟶ B) (x : Sec A) :
    pointwise f (delta A x) = delta B (pointwise f x) := by
  funext n
  refine (map_sub (f.app (op n)).hom (x n) _).trans ?_
  exact congrArg (fun z ↦ f.app (op n) (x n) - z)
    (ConcreteCategory.congr_hom (f.naturality (down n)) (x (n+1)))

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
