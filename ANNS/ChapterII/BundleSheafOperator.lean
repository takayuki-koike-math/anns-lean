module

public import ANNS.ChapterII.BundleSheafLocal
public import ANNS.ChapterII.BundleSheafAtlas

/-! # ANNS II.3.108. Coordinate operators and continuity on individual fibres. -/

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
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]

variable [FiniteDimensional ℂ F] (b : Family V W)

variable (F G) in
def coord (p x : S) : F →L[ℂ] G :=
  ((trivializationAt G W p).continuousLinearMapAt ℂ x).toLinearMap.comp
    ((b x).comp ((trivializationAt F V p).symmL ℂ x).toLinearMap)
  |>.toContinuousLinearMap

theorem coord_apply (p x : S) (v : F) :
    coord F G b p x v = (trivializationAt G W p).continuousLinearMapAt ℂ x
      (b x ((trivializationAt F V p).symmL ℂ x v)) := rfl

theorem coord_eval {p x : S} (v : V x)
    (hx : x ∈ (trivializationAt F V p).baseSet)
    (hy : x ∈ (trivializationAt G W p).baseSet) :
    (trivializationAt G W p ⟨x,b x v⟩).2 =
      coord F G b p x (trivializationAt F V p ⟨x,v⟩).2 := by
  rw [coord_apply,← (trivializationAt F V p).continuousLinearMapAt_apply_of_mem ℂ hx v,
    (trivializationAt F V p).symmL_continuousLinearMapAt hx,
    (trivializationAt G W p).continuousLinearMapAt_apply_of_mem ℂ hy]

variable (F G) in
def onFibers (x : S) : V x →L[ℂ] W x where
  toLinearMap := b x
  cont := by
    let L := trivializationAt F V x
    let D := trivializationAt G W x
    have h := (D.symmL ℂ x).continuous.comp ((coord F G b x x).continuous.comp
      (L.continuousLinearMapAt ℂ x).continuous)
    apply h.congr
    intro v
    simp only [Function.comp_apply,coord_apply,L,D]
    rw [(trivializationAt F V x).symmL_continuousLinearMapAt
      (FiberBundle.mem_baseSet_trivializationAt F V x),
      (trivializationAt G W x).symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt G W x)]
    rfl

theorem onFibers_apply (x : S) (v : V x) : onFibers F G b x v = b x v := rfl

end ANNS.ChapterII.Ringed.BundleSections
