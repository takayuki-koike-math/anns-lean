module

public import ANNS.ChapterII.BundleSheafOperator
public import ANNS.ChapterII.BundleSheafSmooth

/-! # ANNS II.3.108. Smoothness on the total space follows from the action on smooth sections. -/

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
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)]
    [VectorBundle ℝ G W]

open Splitting

theorem compatible_smooth {q : ∀ x, V x →L[ℂ] W x}
    (h : ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G q)) :
    Compatible (smoothSections F V H) (smoothSections G W H) (fun x ↦ (q x).toLinearMap) :=
  compatible_of_good (P := smoothSections F V H) (Q := smoothSections G W H)
    (b := fun x ↦ (q x).toLinearMap) (fun f x hf ↦ h.contMDiffAt.comp
      (f := fun y ↦ TotalSpace.mk' F y (f y)) x hf)

variable [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
    {b : Family V W} (h : Compatible (smoothSections F V H) (smoothSections G W H) b)

include h in
theorem Compatible.smooth_coord (p : S) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞
      (fun x ↦ (coord F G b p x).restrictScalars ℝ) p := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  apply Splitting.smooth_clm
  intro u
  let L := trivializationAt F V p
  let D := trivializationAt G W p
  have hg := h.good smooth_local (U := ⟨L.baseSet,L.open_baseSet⟩)
    (fun y ↦ L.symmL ℂ y u) (fun _ hy ↦ smooth_write (e := L) u hy)
    p (FiberBundle.mem_baseSet_trivializationAt F V p)
  change ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞
    (fun y ↦ TotalSpace.mk' G y (b y (L.symmL ℂ y u))) p at hg
  rw [contMDiffAt_section_iff] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [D.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt G W p)]
    with y hy
  exact D.continuousLinearMapAt_apply_of_mem ℂ hy _

include h in
theorem Compatible.smooth :
    ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞
      (bundleMap F G (onFibers F G b)) := by
  intro z
  have hz : ContMDiffAt (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
      (id : TotalSpace F V → TotalSpace F V) z := contMDiffAt_id
  obtain ⟨hp,ht⟩ := contMDiffAt_totalSpace_iff.mp hz
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨hp,?_⟩
  have hA := (h.smooth_coord z.proj).comp (f := π F V) z hp
  apply (hA.clm_apply ht).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    ((trivializationAt F V z.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ z.proj)),
    hp.continuousAt.preimage_mem_nhds ((trivializationAt G W z.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ z.proj))] with y hy hy'
  exact coord_eval b (p := z.proj) y.snd hy hy'

theorem smooth_iff (q : ∀ x, V x →L[ℂ] W x) :
    ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G q) ↔
    Compatible (smoothSections F V H) (smoothSections G W H) (fun x ↦ (q x).toLinearMap) :=
  ⟨compatible_smooth,fun h ↦ h.smooth⟩

end ANNS.ChapterII.Ringed.BundleSections
