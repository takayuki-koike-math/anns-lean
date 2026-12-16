module

public import ANNS.ChapterII.BundleSheafSplit
public import ANNS.ChapterII.SplittingRegularity

/-! # ANNS II.3.108. A finite-dimensional bundle trivialization gives a frame of the section sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Bundle Filter Topology
open scoped Manifold ContDiff
open Descent.Frame
variable {S : TopCat.{0}} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]

variable {B : Functions S} {P : Regular B V} {I : Type} [Fintype I]

def ofTrivialization (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (c : F ≃L[ℂ] (I → ℂ))
    (coord : ∀ f x, x ∈ e.baseSet → P.good f x →
      ∀ i, B.good (fun y ↦ c (e.continuousLinearMapAt ℂ y (f y)) i) x)
    (constant : ∀ v x, x ∈ e.baseSet → P.good (fun y ↦ e.symmL ℂ y v) x) :
    BasisChart P ⟨e.baseSet,e.open_baseSet⟩ I where
  read x := c.toLinearEquiv.toLinearMap.comp (e.continuousLinearMapAt ℂ x).toLinearMap
  write x := (e.symmL ℂ x).toLinearMap.comp c.symm.toLinearEquiv.toLinearMap
  left x hx v := by
    change e.symmL ℂ x (c.symm (c (e.continuousLinearMapAt ℂ x v))) = v
    rw [c.symm_apply_apply,e.symmL_continuousLinearMapAt hx]
  right x hx v := by
    change c (e.continuousLinearMapAt ℂ x (e.symmL ℂ x (c.symm v))) = v
    rw [e.continuousLinearMapAt_symmL hx,c.apply_symm_apply]
  good := coord
  constant v := constant (c.symm v)

def coordinates (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm

omit [VectorBundle ℂ F V] in
theorem framed_of_trivializations [FiniteDimensional ℂ F]
    (chart : ∀ e : Trivialization F (π F V), [MemTrivializationAtlas e] →
      BasisChart P ⟨e.baseSet,e.open_baseSet⟩ (Fin (Module.finrank ℂ F))) : Framed P :=
  fun x ↦ ⟨_,FiberBundle.mem_baseSet_trivializationAt F V x,_,inferInstance,
    ⟨chart (trivializationAt F V x)⟩⟩

end ANNS.ChapterII.Ringed.BundleSections
