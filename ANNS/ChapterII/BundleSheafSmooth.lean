module

public import ANNS.ChapterII.BundleSheafAtlas

/-! # ANNS II.3.108. Smooth sections over a real manifold form a module over smooth complex functions. -/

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
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]

variable (F V H) in
def smoothSections : Regular (Functions.smooth 𝓘(ℝ,H) S) V where
  good f x := ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
    (fun y ↦ TotalSpace.mk' F y (f y)) x
  zero _ := contMDiffAt_zeroSection ℝ V
  add {f g x} h k := by
    rw [contMDiffAt_section_iff] at h k ⊢
    apply (h.add k).congr_of_eventuallyEq
    let e := trivializationAt F V x
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
      with y hy
    exact (e.linear ℂ hy).map_add _ _
  smul {a f x} h k := by
    change ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ a x at h
    rw [contMDiffAt_section_iff] at k ⊢
    apply (((ContinuousLinearMap.lsmul ℝ ℂ (E := F)).contMDiff.contMDiffAt.comp x h).clm_apply
      k).congr_of_eventuallyEq
    let e := trivializationAt F V x
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
      with y hy
    exact (e.linear ℂ hy).map_smul _ _

theorem smooth_local : Local (smoothSections F V H) := by
  intro f g x h he
  change ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
    (fun y ↦ TotalSpace.mk' F y (f y)) x at h
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg (TotalSpace.mk' F y) hy.symm

variable {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

theorem smooth_read {f : ∀ x, V x} {x : S} (hx : x ∈ e.baseSet)
    (hf : (smoothSections F V H).good f x) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F) ∞ (fun y ↦ e.continuousLinearMapAt ℂ y (f y)) x := by
  change ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
    (fun y ↦ TotalSpace.mk' F y (f y)) x at hf
  apply ((e.contMDiffAt_section_iff hx).mp hf).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℂ hy _

theorem smooth_write (v : F) {x : S} (hx : x ∈ e.baseSet) :
    (smoothSections F V H).good (fun y ↦ e.symmL ℂ y v) x := by
  apply (e.contMDiffAt_section_iff hx).mpr
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hy _).symm.trans
    (e.continuousLinearMapAt_symmL hy v)

variable [FiniteDimensional ℂ F]

theorem smooth_framed : Framed (smoothSections F V H) := by
  apply framed_of_trivializations (F := F)
  intro d hd
  refine ofTrivialization d (coordinates F) ?_ ?_
  · intro f x hx hf i
    let l : F →L[ℝ] ℂ := ((ContinuousLinearMap.proj i).comp
      (coordinates F).toContinuousLinearMap).restrictScalars ℝ
    exact l.contMDiff.contMDiffAt.comp x (smooth_read (e := d) hx hf)
  · exact fun v _ hx ↦ smooth_write (e := d) v hx

theorem smooth_finite :
    Modules.FiniteLocallyFree (smoothSections F V H).sheaf :=
  (smooth_framed (H := H) (F := F) (V := V)).finite

end ANNS.ChapterII.Ringed.BundleSections
