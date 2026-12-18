module

public import Oka.HyperExactUnit

/-! For a left exact additive functor the map from the homology after applying the functor to its value on homology need not be invertible. -/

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
variable {X Y : C} (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {S T : ShortComplex C}

def cycleLift (S : ShortComplex C) :
    { v : (S.map F).cycles ⟶ F.obj S.cycles //
      v ≫ F.map S.iCycles = (S.map F).iCycles } :=
  KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _ S.cyclesIsKernel F)
    (S.map F).iCycles (S.map F).iCycles_g

abbrev cycle (S : ShortComplex C) : (S.map F).cycles ⟶ F.obj S.cycles :=
  (cycleLift F S).1

@[reassoc]
theorem cycle_i (S : ShortComplex C) :
    cycle F S ≫ F.map S.iCycles = (S.map F).iCycles := (cycleLift F S).2

@[reassoc]
theorem cycle_natural (u : S ⟶ T) :
    ShortComplex.cyclesMap (F.mapShortComplex.map u) ≫ cycle F T =
      cycle F S ≫ F.map (ShortComplex.cyclesMap u) := by
  erw [← cancel_mono (F.map T.iCycles),assoc,cycle_i,ShortComplex.cyclesMap_i,
    assoc,← F.map_comp,ShortComplex.cyclesMap_i,F.map_comp,← assoc,cycle_i]
  rfl

theorem boundary (S : ShortComplex C) :
    (S.map F).toCycles ≫ cycle F S = F.map S.toCycles := by
  rw [← cancel_mono (F.map S.iCycles),assoc,cycle_i,ShortComplex.toCycles_i,
    ← F.map_comp,ShortComplex.toCycles_i]
  rfl

def hom (S : ShortComplex C) : (S.map F).homology ⟶ F.obj S.homology :=
  (S.map F).descHomology (cycle F S ≫ F.map S.homologyπ)
    (by rw [← assoc,boundary,← F.map_comp,ShortComplex.toCycles_comp_homologyπ,F.map_zero])

@[reassoc]
theorem hom_π (S : ShortComplex C) :
    (S.map F).homologyπ ≫ hom F S = cycle F S ≫ F.map S.homologyπ :=
  ShortComplex.π_descHomology _ _ _

@[reassoc]
theorem hom_natural (u : S ⟶ T) :
    ShortComplex.homologyMap (F.mapShortComplex.map u) ≫ hom F T =
      hom F S ≫ F.map (ShortComplex.homologyMap u) := by
  erw [← cancel_epi (S.map F).homologyπ,ShortComplex.homologyπ_naturality_assoc,
    hom_π,cycle_natural_assoc,← F.map_comp,← ShortComplex.homologyπ_naturality,
    F.map_comp,hom_π_assoc]

def comparison : F.mapShortComplex ⋙ ShortComplex.homologyFunctor D ⟶
    ShortComplex.homologyFunctor C ⋙ F where
  app := hom F
  naturality _ _ u := hom_natural F u
end Oka.Grauert.Hyper.Exchange
