module

public import ANNS.ChapterI.ComplexRealBundle

/-! # The complex Hom bundle is smooth over a real smooth base

The usual complex Hom topology and its actual fibers are retained. Its real
coordinate changes are compositions of the original smooth complex changes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ComplexBundle

variable {M F G : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    {B D : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [∀ x,NormedAddCommGroup (D x)] [∀ x,NormedSpace ℂ (D x)]
    [∀ x,NormedSpace ℝ (D x)] [∀ x,IsScalarTower ℝ ℂ (D x)]
    [TopologicalSpace (TotalSpace F B)] [TopologicalSpace (TotalSpace G D)]
    [FiberBundle F B] [VectorBundle ℂ F B] [VectorBundle ℝ F B]
    [FiberBundle G D] [VectorBundle ℂ G D] [VectorBundle ℝ G D]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] {n : ℕ∞ω}
    [ContMDiffVectorBundle n F B I] [ContMDiffVectorBundle n G D I]

theorem smooth_homCoordChange (e e' : Trivialization F (π F B))
    (f f' : Trivialization G (π G D))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    [MemTrivializationAtlas f] [MemTrivializationAtlas f'] :
    ContMDiffOn I 𝓘(ℝ,(F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) n
      (fun x ↦ (Pretrivialization.continuousLinearMapCoordChange (RingHom.id ℂ) e e' f f' x).restrictScalars ℝ)
      (e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet)) := by
  let _ : NormedAddCommGroup (F →L[ℂ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℂ] F) := inferInstance
  let _ : NormedAddCommGroup (G →L[ℂ] G) := inferInstance
  let _ : NormedSpace ℝ (G →L[ℂ] G) := inferInstance
  let _ : NormedAddCommGroup (F →L[ℂ] G) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℂ] G) := inferInstance
  let _ : NormedAddCommGroup ((F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) := inferInstance
  let _ : NormedSpace ℝ ((F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) := inferInstance
  let pre : (F →L[ℂ] F) →L[ℝ] ((F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) :=
    ((ContinuousLinearMap.compL ℂ F F G).flip).bilinearRestrictScalars ℝ
  let post : (G →L[ℂ] G) →L[ℝ] ((F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) :=
    (ContinuousLinearMap.compL ℂ F G G).bilinearRestrictScalars ℝ
  have ha := (smooth_complexCoordChange I e' e (n := n)).mono
    (show e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet) ⊆ e'.baseSet ∩ e.baseSet by mfld_set_tac)
  have hb := (smooth_complexCoordChange I f f' (n := n)).mono
    (show e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet) ⊆ f.baseSet ∩ f'.baseSet by mfld_set_tac)
  have hpre : ContMDiffOn I 𝓘(ℝ,(F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) n
      (fun x ↦ pre (e'.coordChangeL ℂ e x).toContinuousLinearMap)
      (e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet)) :=
    by
      intro x hx
      exact pre.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (ha x hx)
  have hpost : ContMDiffOn I 𝓘(ℝ,(F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) n
      (fun x ↦ post (f.coordChangeL ℂ f' x).toContinuousLinearMap)
      (e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet)) :=
    by
      intro x hx
      exact post.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (hb x hx)
  apply (hpost.clm_comp hpre).congr
  intro x _
  ext L v
  rfl

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
  [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)]
  [VectorBundle ℝ F B] [VectorBundle ℝ G D] in
theorem realHomVectorBundle : VectorBundle ℝ (F →L[ℂ] G) (fun x ↦ B x →L[ℂ] D x) :=
  realVectorBundle

theorem smoothHomVectorBundle :
    letI := realHomVectorBundle (F := F) (G := G) (B := B) (D := D)
    ContMDiffVectorBundle n (F →L[ℂ] G) (fun x ↦ B x →L[ℂ] D x) I := by
  let _ := realHomVectorBundle (F := F) (G := G) (B := B) (D := D)
  constructor
  rintro _ _ ⟨p,hp,rfl⟩ ⟨p',hp',rfl⟩
  rcases hp with ⟨e,f,he,hf,rfl⟩
  rcases hp' with ⟨e',f',he',hf',rfl⟩
  let _ : MemTrivializationAtlas e := he
  let _ : MemTrivializationAtlas e' := he'
  let _ : MemTrivializationAtlas f := hf
  let _ : MemTrivializationAtlas f' := hf'
  apply (smooth_homCoordChange I e e' f f').congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro L
  change (e.continuousLinearMap (RingHom.id ℂ) f).coordChangeL ℝ
      (e'.continuousLinearMap (RingHom.id ℂ) f') x L=_
  rw [Trivialization.coordChangeL_apply _ _ hx]
  exact (Pretrivialization.continuousLinearMapCoordChange_apply (RingHom.id ℂ) e e' f f' x hx L).symm

end ANNS.ComplexBundle
