module

public import ANNS.ChapterII.BundleSheafOperator
public import ANNS.ChapterII.BundleSheafContinuous

/-! # ANNS II.3.108. Recover continuity on total spaces by testing constant sections in a frame. -/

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

open Splitting

theorem compatible_continuous {q : ∀ x, V x →L[ℂ] W x}
    (h : Continuous (bundleMap F G q)) :
    Compatible (continuousSections F V) (continuousSections G W) (fun x ↦ (q x).toLinearMap) :=
  compatible_of_good (P := continuousSections F V) (Q := continuousSections G W)
    (b := fun x ↦ (q x).toLinearMap) (fun f x hf ↦ h.continuousAt.comp
    (f := fun y ↦ TotalSpace.mk' F y (f y)) (x := x) hf)

variable [FiniteDimensional ℂ F] {b : Family V W}
    (h : Compatible (continuousSections F V) (continuousSections G W) b)

include h in
theorem Compatible.continuous_coord (p : S) : ContinuousAt (coord F G b p) p := by
  apply continuousAt_clm_apply.mpr
  intro u
  let L := trivializationAt F V p
  let D := trivializationAt G W p
  have hg := h.good continuous_local (U := ⟨L.baseSet,L.open_baseSet⟩)
    (fun y ↦ L.symmL ℂ y u) (fun _ hy ↦ continuous_write (e := L) u hy)
    p (FiberBundle.mem_baseSet_trivializationAt F V p)
  exact continuous_read (e := D) (FiberBundle.mem_baseSet_trivializationAt G W p) hg

include h in
theorem Compatible.continuous : Continuous (bundleMap F G (onFibers F G b)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : ContinuousAt (id : TotalSpace F V → TotalSpace F V) z := continuousAt_id
  obtain ⟨hp,ht⟩ := (FiberBundle.continuousAt_totalSpace _ _).mp hz
  apply (FiberBundle.continuousAt_totalSpace _ _).mpr
  refine ⟨hp,?_⟩
  have hA := (h.continuous_coord z.proj).comp (f := π F V) (x := z) hp
  apply (hA.clm_apply ht).congr_of_eventuallyEq
  filter_upwards [hp.preimage_mem_nhds ((trivializationAt F V z.proj).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ z.proj)),
    hp.preimage_mem_nhds ((trivializationAt G W z.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ z.proj))] with y hy hy'
  exact coord_eval b (p := z.proj) y.snd hy hy'

theorem continuous_iff (q : ∀ x, V x →L[ℂ] W x) :
    Continuous (bundleMap F G q) ↔
    Compatible (continuousSections F V) (continuousSections G W) (fun x ↦ (q x).toLinearMap) :=
  ⟨compatible_continuous,fun h ↦ h.continuous⟩

end ANNS.ChapterII.Ringed.BundleSections
