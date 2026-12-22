module

public import Oka.HyperDiagonal
public import Oka.HyperLast
public import Oka.DerivedAdditive

/-! Vanishing along a diagonal, and restriction to lower and upper truncations. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated Oka.Grauert.Horseshoe
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]

theorem zero_test (D : Type u') [Category.{v'} D] [Abelian D] :
    ExactMiddle (fun A : D => IsZero A) where
  zero := id
  of_iso := fun e h => h.of_iso e
  exact := fun _ h x y => h.isZero_X₂ (x.eq_of_src _ _) (y.eq_of_tgt _ _)

theorem diagonal_zero (M : DerivedCategory.Plus C) (n : ℤ)
    (t : ∀ i : ℤ, i ≤ n → IsZero ((F.rightDerived (n-i).toNat).obj (coh M i))) :
    IsZero ((derivedH F n).obj M) := by
  obtain ⟨l,k⟩ := M.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff M l).mp k
  exact (zero_test D).diagonal F M l n (fun i _ => t i)

theorem vanish_low (M : DerivedCategory.Plus C) (u n : ℤ)
    (t : ∀ i : ℤ, i ≤ u → i ≤ n → IsZero ((F.rightDerived (n-i).toNat).obj (coh M i))) :
    IsZero ((derivedH F n).obj (cut M u).obj₁) := by
  refine diagonal_zero F _ n ?_
  intro i e
  rcases le_or_gt i u with h|h
  · exact (t i h e).of_iso ((F.rightDerived (n-i).toNat).mapIso (leftIso M u i h))
  · let _ := cut_le M u
    let _ := Horseshoe.derived_additive F (n-i).toNat
    exact (F.rightDerived (n-i).toNat).map_isZero
      ((cut M u).obj₁.isZero_homology_of_isLE u i h)

theorem vanish_high (M : DerivedCategory.Plus C) (u n : ℤ)
    (t : ∀ i : ℤ, u < i → i ≤ n → IsZero ((F.rightDerived (n-i).toNat).obj (coh M i))) :
    IsZero ((derivedH F n).obj (cut M u).obj₃) := by
  let _ := cut_ge M u
  refine (zero_test D).diagonal F _ (u+1) n ?_
  intro i h e
  exact (t i (by omega) e).of_iso ((F.rightDerived (n-i).toNat).mapIso
    (rightIso M u i (by omega)).symm)
end Oka.Grauert.Hyper
