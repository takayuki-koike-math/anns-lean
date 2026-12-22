module

public import Oka.HyperSequence

/-! Properties closed under kernels, cokernels and extensions propagate through four terms of a long exact sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {P : D → Prop}

structure Stable (P : D → Prop) : Prop where
  zero : ∀ {A : D}, IsZero A → P A
  of_iso : ∀ {A B : D}, (A ≅ B) → P B → P A
  kernel : ∀ {A B : D} (v : A ⟶ B), P A → P B → P (Limits.kernel v)
  cokernel : ∀ {A B : D} (v : A ⟶ B), P A → P B → P (Limits.cokernel v)
  extension : ∀ (S : ShortComplex D), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂

theorem Stable.triangle (s : Stable P) (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _) (n : ℤ)
    (a : P ((derivedH F (n-1)).obj T.obj₃))
    (b : P ((derivedH F n).obj T.obj₁))
    (c : P ((derivedH F n).obj T.obj₃))
    (d : P ((derivedH F (n+1)).obj T.obj₁)) :
    P ((derivedH F n).obj T.obj₂) :=
  s.extension (window F T hT n) (shortExact F T hT n)
    (s.cokernel (boundary F T (n-1) n (by omega)) a b)
    (s.kernel (boundary F T n (n+1) rfl) c d)

theorem Stable.layer (s : Stable P) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a] (e : a ≤ n)
    (h : P ((F.rightDerived (n-a).toNat).obj (coh M a))) :
    P ((derivedH F n).obj (cut M a).obj₁) := by
  obtain ⟨u⟩ := Hyper.layer M a
  exact s.of_iso ((derivedH F n).mapIso u ≪≫ singleNonnegative F (coh M a) a n e) h
end Oka.Grauert.Hyper
