module

public import ANNS.ChapterII.SplittingTotal

/-! # ANNS II.3.108. From total-space regularity to regularity in Hom -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

open Set Function TopologicalSpace Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Splitting


open ANNS.OrthogonalSplitting
variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]


variable {b : (x : X) → V x →L[ℂ] W x}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
theorem continuous_hom [FiniteDimensional ℂ F] (hb : Continuous (bundleMap F G b)) :
    Continuous (total F G b) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id,continuousAt_clm_apply.mpr ?_⟩
  intro u
  let L := trivializationAt F V p
  let D := trivializationAt G W p
  let a (x : X) := L.symmL ℂ x u
  have ha : ContinuousAt (fun x ↦ TotalSpace.mk' F x (a x)) p := by
    rw [FiberBundle.continuousAt_section]
    apply (continuousAt_const (y := u)).congr_of_eventuallyEq
    filter_upwards [L.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p)] with x hx
    exact (L.continuousLinearMapAt_apply_of_mem ℂ hx (a x)).symm.trans
      (L.continuousLinearMapAt_symmL hx u)
  have hc : ContinuousAt (fun x ↦ TotalSpace.mk' G x (b x (a x))) p :=
    hb.continuousAt.comp ha
  rw [FiberBundle.continuousAt_section] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [D.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p)] with x hx
  exact D.continuousLinearMapAt_apply_of_mem ℂ hx (b x (a x))

theorem continuous_quotient [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] [T2Space X] [ParacompactSpace X]
    (hb : Continuous (bundleMap F G b)) (hp : ∀ x, Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℂ] V x, Continuous (bundleMap G F S) ∧
      Function.RightInverse (bundleMap G F S) (bundleMap F G b) ∧
      ∀ x, IsCompl (b x).toLinearMap.ker (S x).toLinearMap.range := by
  exact continuous_total (continuous_hom hb) hp

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x,Module ℝ (V x)] [∀ x,IsScalarTower ℝ ℂ (V x)] [∀ x,ContinuousSMul ℝ (V x)]
    [∀ x,Module ℝ (W x)] [∀ x,IsScalarTower ℝ ℂ (W x)] [∀ x,ContinuousSMul ℝ (W x)]
    [VectorBundle ℝ F V] [VectorBundle ℝ G W]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]

open Module in
omit [NormedSpace ℂ F] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G] in
theorem smooth_clm [FiniteDimensional ℝ F] {f : X → F →L[ℝ] G} {p : X}
    (h : ∀ u, ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,G) ∞ (fun x ↦ f x u) p) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞ f p := by
  let e : (F →L[ℝ] G) ≃L[ℝ] Fin (finrank ℝ F) → G :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing _)
  have he : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,Fin (finrank ℝ F) → G) ∞ (e ∘ f) p :=
    contMDiffAt_pi_module_iff.mpr fun i ↦ h _
  have hh : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞ (fun x ↦ e.symm (e (f x))) p :=
    e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp p he
  simpa only [e.symm_apply_apply] using hh

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    [∀ x, ContinuousSMul ℂ (W x)] [∀ x, ContinuousSMul ℝ (V x)] in
theorem smooth_hom [FiniteDimensional ℂ F]
    (hb : ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G b)) :
    SmoothHom H F G (fun x ↦ (b x).restrictScalars ℝ) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,smooth_clm ?_⟩
  intro u
  let L := trivializationAt F V p
  let D := trivializationAt G W p
  let a (x : X) := L.symmL ℝ x u
  have ha : ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞
      (fun x ↦ TotalSpace.mk' F x (a x)) p := by
    rw [contMDiffAt_section_iff]
    apply (contMDiffAt_const (c := u)).congr_of_eventuallyEq
    filter_upwards [L.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p)] with x hx
    exact (L.continuousLinearMapAt_apply_of_mem ℝ hx (a x)).symm.trans
      (L.continuousLinearMapAt_symmL hx u)
  have hc : ContMDiffAt 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞
      (fun x ↦ TotalSpace.mk' G x (b x (a x))) p :=
    hb.contMDiffAt.comp p ha
  rw [contMDiffAt_section_iff] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [D.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p)] with x hx
  exact D.continuousLinearMapAt_apply_of_mem ℝ hx (b x (a x))

variable [IsManifold 𝓘(ℝ,H) ∞ X] [FiniteDimensional ℝ H]
    [T2Space X] [SigmaCompactSpace X] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

theorem smooth_quotient
    (hs : ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G b))
    (hp : ∀ x,Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℂ] V x,
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,G)) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞ (bundleMap G F S) ∧
      Function.RightInverse (bundleMap G F S) (bundleMap F G b) ∧
      ∀ x, IsCompl (b x).toLinearMap.ker (S x).toLinearMap.range := by
  exact smooth_total (smooth_hom hs) hp

end ANNS.ChapterII.Splitting
