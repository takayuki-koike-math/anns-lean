module

public import Oka.HyperTermConvergence
public import Oka.HyperSpectralRange

/-! Upper, lower and support vanishings propagate from the first page to every later page. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)

theorem bottom (p q : ℤ) (h : q < 0) :
    IsZero (((first F K l).page 1).X (p,q)) :=
  (below F ((DerivedCategory.Plus.singleFunctor C (p+l)).obj (K.obj.X (p+l)))
    (p+l) (p+q+l) (by omega)).of_iso (pageOneSingle F K l p q)

theorem vanishes (p q r : ℤ) (hr : 1 ≤ r)
    (h : q < 0 ∨ IsZero (K.obj.X (p+l)) ∨
      IsZero ((F.rightDerived q.toNat).obj (K.obj.X (p+l)))) :
    IsZero (((first F K l).page r hr).X (p,q)) := by
  have z : IsZero (((first F K l).page 1).X (p,q)) := by
    rcases lt_or_ge q 0 with b|b
    · exact bottom F K l p q b
    obtain ⟨q,rfl⟩ : ∃ i : ℕ, q = (i : ℤ) := ⟨q.toNat,by omega⟩
    refine IsZero.of_iso ?_ (pageOne F K l p q)
    rcases h with v|v|v
    · omega
    · let _ := Horseshoe.derived_additive F q
      exact (F.rightDerived q).map_isZero v
    · simpa only [Int.toNat_natCast] using v
  rcases eq_or_lt_of_le hr with e|e
  · subst r; exact z
  have g : ((first F K l).page 1).ExactAt (p,q) :=
    (exactAt_iff _ _).mpr (ShortComplex.exact_of_isZero_X₂ _ z)
  exact pages_zero (sequence F K l) _ (g.isZero_homology.of_iso (pageTwo F K l p q).symm)
    r (by omega)

theorem quadrant [K.obj.IsStrictlyGE l] (p q r : ℤ) (hr : 1 ≤ r)
    (h : p < 0 ∨ q < 0) : IsZero (((first F K l).page r hr).X (p,q)) :=
  vanishes F K l p q r hr (h.elim
    (fun e => .inr (.inl ((CochainComplex.isStrictlyGE_iff K.obj l).mp
      inferInstance _ (by omega)))) Or.inl)
end Oka.Grauert.Hyper.Terms
