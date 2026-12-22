module

public import Oka.HyperBottomHom

/-! An isolated middle term computes homology naturally, including the canonical map through a left exact functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable {S T : ShortComplex C}

def Isolated (S : ShortComplex C) : Prop := S.f = 0 ∧ S.g = 0

variable (s : Isolated S) (t : Isolated T)
include s

theorem Isolated.map : Isolated (S.map F) := by
  change F.map S.f = 0 ∧ F.map S.g = 0
  rw [s.1,s.2,F.map_zero,F.map_zero]
  exact ⟨rfl,rfl⟩

def focus : S.homology ≅ S.X₂ :=
  let _ := S.isIso_homologyπ s.1
  let _ := S.isIso_iCycles s.2
  (asIso S.homologyπ).symm ≪≫ asIso S.iCycles

@[reassoc]
theorem focus_π : S.homologyπ ≫ (focus s).hom = S.iCycles := by
  have := S.isIso_homologyπ s.1
  simp [focus]

@[reassoc]
theorem focus_natural (u : S ⟶ T) :
    ShortComplex.homologyMap u ≫ (focus t).hom = (focus s).hom ≫ u.τ₂ := by
  rw [← cancel_epi S.homologyπ, ← assoc, ShortComplex.homologyπ_naturality, assoc,
    focus_π, ← assoc, focus_π, ShortComplex.cyclesMap_i]

variable [PreservesFiniteLimits F]

@[reassoc]
theorem focus_map : hom F S ≫ F.map (focus s).hom = (focus (s.map F)).hom := by
  rw [← cancel_epi (S.map F).homologyπ, ← assoc, hom_π, assoc,
    ← F.map_comp, focus_π, cycle_i, focus_π]
end Oka.Grauert.Hyper.Exchange
