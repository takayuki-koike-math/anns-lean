module

public import Oka.HyperLeftHomology

/-! Transitivity of the left exact comparison on cycles and on homology, before passing to derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u v' u' w w' u₁ v₁ w₁
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {S T : ShortComplex C}
variable {E : Type u₁} [Category.{v₁} E] [Abelian E]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

theorem cycle_comp (S : ShortComplex C) :
    cycle (F ⋙ G) S = cycle G (S.map F) ≫ G.map (cycle F S) := by
  erw [← cancel_mono (G.map (F.map S.iCycles)),cycle_i,assoc,
    ← G.map_comp,cycle_i,cycle_i]
  rfl

theorem hom_comp (S : ShortComplex C) :
    hom (F ⋙ G) S = hom G (S.map F) ≫ G.map (hom F S) := by
  apply (cancel_epi (S.map (F ⋙ G)).homologyπ).mp
  rw [hom_π,cycle_comp,assoc]
  change _ = ((S.map F).map G).homologyπ ≫ hom G (S.map F) ≫ G.map (hom F S)
  rw [hom_π_assoc,← G.map_comp,hom_π,G.map_comp]
  rfl
end Oka.Grauert.Hyper.Exchange
