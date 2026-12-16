module

public import ANNS.ChapterII.BundleSheafAtlas

/-! # ANNS II.3.108. The sheaf of continuous sections of a complex vector bundle. -/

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

variable (F V) in
def continuousSections : Regular (Functions.continuous S) V where
  good f x := ContinuousAt (fun y ↦ TotalSpace.mk' F y (f y)) x
  zero x := Trivialization.continuousAt_zeroSection ℂ x
  add {f g x} h k := by
    rw [FiberBundle.continuousAt_section] at h k ⊢
    apply (h.add k).congr_of_eventuallyEq
    let e := trivializationAt F V x
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
      with y hy
    exact (e.linear ℂ hy).map_add _ _
  smul {a f x} h k := by
    change ContinuousAt a x at h
    rw [FiberBundle.continuousAt_section] at k ⊢
    apply (h.smul k).congr_of_eventuallyEq
    let e := trivializationAt F V x
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
      with y hy
    exact (e.linear ℂ hy).map_smul _ _

theorem continuous_local : Local (continuousSections F V) := by
  intro f g x h he
  change ContinuousAt (fun y ↦ TotalSpace.mk' F y (f y)) x at h
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg (TotalSpace.mk' F y) hy.symm

variable {e : Trivialization F (π F V)} [MemTrivializationAtlas e]

theorem continuous_read {f : ∀ x, V x} {x : S} (hx : x ∈ e.baseSet)
    (hf : (continuousSections F V).good f x) :
    ContinuousAt (fun y ↦ e.continuousLinearMapAt ℂ y (f y)) x := by
  have he := e.continuousOn.continuousAt
    (e.open_source.mem_nhds (show TotalSpace.mk' F x (f x) ∈ e.source from e.mem_source.mpr hx))
  apply (he.comp (f := fun y ↦ TotalSpace.mk' F y (f y)) (x := x) hf).snd.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℂ hy _

theorem continuous_write (v : F) {x : S} (hx : x ∈ e.baseSet) :
    (continuousSections F V).good (fun y ↦ e.symmL ℂ y v) x := by
  apply (e.continuousAt_symm_prodMk_left (v := v) hx).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [e.symmL_apply hy]
  exact e.mk_symm hy v

variable [FiniteDimensional ℂ F]

theorem continuous_framed : Framed (continuousSections F V) := by
  apply framed_of_trivializations (F := F)
  intro d hd
  refine ofTrivialization d (coordinates F) ?_ ?_
  · intro f x hx hf i
    exact ((continuous_apply i).comp (coordinates F).continuous).continuousAt.comp
      (continuous_read (e := d) hx hf)
  · exact fun v _ hx ↦ continuous_write (e := d) v hx

theorem continuous_finite :
    Modules.FiniteLocallyFree (continuousSections F V).sheaf :=
  (continuous_framed (F := F) (V := V)).finite

end ANNS.ChapterII.Ringed.BundleSections
