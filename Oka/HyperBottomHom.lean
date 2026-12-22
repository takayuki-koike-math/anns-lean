module

public import Oka.HyperLeftHomology

/-! When the incoming differential vanishes, the map from homology after a left exact functor to the image of homology is invertible. -/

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

theorem cycle_iso (S : ShortComplex C) : IsIso (cycle F S) := by
  obtain ⟨v,hv⟩ := KernelFork.IsLimit.lift' (S.map F).cyclesIsKernel (F.map S.iCycles)
    (by change F.map S.iCycles ≫ F.map S.g = 0; rw [← F.map_comp,S.iCycles_g,F.map_zero])
  change v ≫ (S.map F).iCycles = F.map S.iCycles at hv
  refine ⟨v, ?_, ?_⟩
  · rw [← cancel_mono (S.map F).iCycles, assoc, hv, cycle_i, id_comp]
  · rw [← cancel_mono (F.map S.iCycles), assoc, cycle_i, hv, id_comp]

theorem bottom_hom (S : ShortComplex C) (h : S.f = 0) : IsIso (hom F S) := by
  have := cycle_iso F S
  have := S.isIso_homologyπ h
  have := (S.map F).isIso_homologyπ (by change F.map S.f = 0; rw [h,F.map_zero])
  exact IsIso.of_isIso_fac_left (hom_π F S)
end Oka.Grauert.Hyper.Exchange
