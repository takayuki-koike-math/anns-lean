module

public import ANNS.ChapterI.VectorBundleModelChange
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Smoothness of a bundle is invariant under continuous linear model changes

The transported coordinate changes are actual conjugates, and continuous
bilinear composition proves their smoothness. This preserves every actual
fiber and supplies the smooth-bundle instance required by section spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.BundleModelChange

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
    (F G : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (B : X → Type*)
    [∀ x,AddCommGroup (B x)] [∀ x,Module 𝕜 (B x)] [∀ x,TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace F B)] (q : F ≃L[𝕜] G)
    [FiberBundle F B] [VectorBundle 𝕜 F B]
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
    (I : ModelWithCorners 𝕜 EB HB) [ChartedSpace HB X] (n : ℕ∞ω)
    [ContMDiffVectorBundle n F B I]

theorem contMDiffVectorBundle :
    letI := totalSpaceTopology F G B
    letI := fiberBundle F G B q.toHomeomorph
    letI := vectorBundle F G B q
    ContMDiffVectorBundle n G B I := by
  let _ := totalSpaceTopology F G B
  let _ := fiberBundle F G B q.toHomeomorph
  let _ := vectorBundle F G B q
  constructor
  rintro _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
  let _ : MemTrivializationAtlas e := ⟨he⟩
  let _ : MemTrivializationAtlas e' := ⟨he'⟩
  have hc : ContMDiffOn I 𝓘(𝕜,G →L[𝕜] G) n (fun x ↦ q.toContinuousLinearMap.comp
      ((e.coordChangeL 𝕜 e' x).toContinuousLinearMap.comp q.symm.toContinuousLinearMap))
      (e.baseSet ∩ e'.baseSet) :=
    contMDiffOn_const.clm_comp
      ((contMDiffOn_coordChangeL (IB := I) (n := n) e e').clm_comp contMDiffOn_const)
  apply hc.congr
  intro x hx
  ext v
  exact coordChange_apply F G B q e e' hx v

omit [ContMDiffVectorBundle n F B I] [VectorBundle 𝕜 F B]
  [∀ x,AddCommGroup (B x)] [∀ x,Module 𝕜 (B x)] in
theorem section_contMDiff_iff (s : ∀ x,B x) :
    letI := totalSpaceTopology F G B
    letI := fiberBundle F G B q.toHomeomorph
    ContMDiff I (I.prod 𝓘(𝕜,G)) n (fun x ↦ (⟨x,s x⟩ : TotalSpace G B)) ↔
      ContMDiff I (I.prod 𝓘(𝕜,F)) n (fun x ↦ (⟨x,s x⟩ : TotalSpace F B)) := by
  let _ := totalSpaceTopology F G B
  let _ := fiberBundle F G B q.toHomeomorph
  constructor
  · intro h x
    have hx := (Bundle.contMDiffAt_totalSpace_iff (IB := I) (F := G)).mp (h x)
    apply (Bundle.contMDiffAt_totalSpace_iff (IB := I) (F := F)).mpr
    refine ⟨hx.1,?_⟩
    have hc := q.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hx.2
    convert hc using 1
    ext y
    exact (q.symm_apply_apply ((trivializationAt F B x) ⟨y,s y⟩).2).symm
  · intro h x
    have hx := (Bundle.contMDiffAt_totalSpace_iff (IB := I) (F := F)).mp (h x)
    apply (Bundle.contMDiffAt_totalSpace_iff (IB := I) (F := G)).mpr
    exact ⟨hx.1,q.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hx.2⟩

end ANNS.BundleModelChange
