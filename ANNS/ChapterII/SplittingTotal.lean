module

public import ANNS.ChapterII.SplittingSmooth

/-! # ANNS II.3.108. Right inverses between the total spaces -/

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


/-- Total-space map over the identity. -/
def bundleMap (F G : Type*) {V W : X → Type*}
    [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)] [∀ x,Module ℂ (V x)]
    [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)] [∀ x,Module ℂ (W x)]
    (b : (x : X) → V x →L[ℂ] W x) : TotalSpace F V → TotalSpace G W :=
  fun z ↦ ⟨z.proj,b z.proj z.snd⟩

variable {b : (x : X) → V x →L[ℂ] W x}

theorem continuous_total [FiniteDimensional ℂ G] [T2Space X] [ParacompactSpace X]
    (hb : Continuous (total F G b)) (hp : ∀ x, Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℂ] V x, Continuous (bundleMap G F S) ∧
      Function.RightInverse (bundleMap G F S) (bundleMap F G b) ∧
      ∀ x, IsCompl (b x).toLinearMap.ker (S x).toLinearMap.range := by
  obtain ⟨S,hS,e,c⟩ := proposition_3_108_i hb hp
  refine ⟨S,?_,?_,c⟩
  · exact Continuous.clm_bundle_apply (F₁ := G) (F₂ := F) (E₁ := W) (E₂ := V)
      (b := π G W) (ϕ := fun z ↦ S z.proj) (v := fun z ↦ z.snd)
      (hS.comp (FiberBundle.continuous_proj G W)) continuous_id
  · rintro ⟨x,w⟩
    exact congrArg (TotalSpace.mk' G x) (DFunLike.congr_fun (e x) w)

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x,Module ℝ (V x)] [∀ x,IsScalarTower ℝ ℂ (V x)] [∀ x,ContinuousSMul ℝ (V x)]
    [∀ x,Module ℝ (W x)] [∀ x,IsScalarTower ℝ ℂ (W x)] [∀ x,ContinuousSMul ℝ (W x)]
    [VectorBundle ℝ F V] [VectorBundle ℝ G W]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]
    [IsManifold 𝓘(ℝ,H) ∞ X] [FiniteDimensional ℝ H]
    [T2Space X] [SigmaCompactSpace X] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

theorem smooth_total (hs : SmoothHom H F G (fun x ↦ (b x).restrictScalars ℝ))
    (hp : ∀ x,Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℂ] V x,
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,G)) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞ (bundleMap G F S) ∧
      Function.RightInverse (bundleMap G F S) (bundleMap F G b) ∧
      ∀ x, IsCompl (b x).toLinearMap.ker (S x).toLinearMap.range := by
  obtain ⟨S,hS,e,c⟩ := proposition_3_108_ii hs hp
  refine ⟨S,?_,?_,c⟩
  · exact ContMDiff.clm_bundle_apply (F₁ := G) (F₂ := F) (E₁ := W) (E₂ := V)
      (b := π G W) (ϕ := fun z ↦ (S z.proj).restrictScalars ℝ) (v := fun z ↦ z.snd)
      (hS.comp (Bundle.contMDiff_proj W)) contMDiff_id
  · rintro ⟨x,w⟩
    exact congrArg (TotalSpace.mk' G x) (DFunLike.congr_fun (e x) w)

end ANNS.ChapterII.Splitting
