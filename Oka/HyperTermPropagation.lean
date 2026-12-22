module

public import Oka.HyperTermRange

/-! Properties stable under kernels, cokernels and extensions may be checked on the right derived functors of the terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)

variable {P : D → Prop} (s : Stable P)
  (t : ∀ (i : ℤ) (q : ℕ), P ((F.rightDerived q).obj (K.obj.X i)))
include s t

theorem initial (x : ℤ × ℤ) : P (((first F K l).page 1).X x) := by
  obtain ⟨p,q⟩ := x
  rcases lt_or_ge q 0 with v|v
  · exact s.zero (bottom F K l p q v)
  obtain ⟨q,rfl⟩ : ∃ i : ℕ, q = (i : ℤ) := ⟨q.toNat,by omega⟩
  exact s.of_iso (pageOne F K l p q) (t _ _)

theorem second (x : ℤ × ℤ) : P (((sequence F K l).page 2).X x) :=
  s.of_iso ((first F K l).iso 1 2 x).symm
    (s.homology _ (initial F K l s t) x)

theorem pages (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) :
    P (((first F K l).page r hr).X x) := by
  rcases eq_or_lt_of_le hr with e|e
  · subst r; exact initial F K l s t x
  exact s.pages (sequence F K l) (second F K l s t) r (by omega) x

theorem filtration [K.obj.IsStrictlyGE l] (n q : ℤ) :
    P ((convergence F K l n).obj q) ∧ P ((convergence F K l n).gr q) :=
  ⟨s.stages _ (second F K l s t) q,s.grades _ (second F K l s t) q⟩

theorem target [K.obj.IsStrictlyGE l] (n : ℤ) :
    P ((derivedH F (n+l)).obj (DerivedCategory.Plus.Q.obj K)) :=
  s.of_iso (convergence F K l n).terminal.symm (filtration F K l s t n _).1
end Oka.Grauert.Hyper.Terms
