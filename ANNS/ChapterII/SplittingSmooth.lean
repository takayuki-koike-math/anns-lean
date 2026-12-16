module

public import ANNS.ChapterII.SplittingComplexPart

/-! # ANNS II.3.108(ii). Splitting of smooth complex vector bundles

Apply I.8.5 after restriction of scalars. Complexifying the right inverse
commutes with all complex-linear bundle frames, so the complex-linear
part is again smooth over the real base.
-/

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

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x,Module ℝ (V x)] [∀ x,IsScalarTower ℝ ℂ (V x)] [∀ x,ContinuousSMul ℝ (V x)]
    [∀ x,Module ℝ (W x)] [∀ x,IsScalarTower ℝ ℂ (W x)] [∀ x,ContinuousSMul ℝ (W x)]
    [VectorBundle ℝ F V] [VectorBundle ℝ G W]

variable {p x : X}

omit [∀ x,IsTopologicalAddGroup (V x)] [∀ x,ContinuousSMul ℂ (V x)]
    [∀ x,ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] in
theorem chart_smul (h : x ∈ (trivializationAt F V p).baseSet) (z : ℂ) (v : V x) :
    (trivializationAt F V p).continuousLinearMapAt ℝ x (z • v) =
      z • (trivializationAt F V p).continuousLinearMapAt ℝ x v := by
  let L := trivializationAt F V p
  have e (v : V x) : L.continuousLinearMapAt ℝ x v = L.continuousLinearMapAt ℂ x v :=
    (L.continuousLinearMapAt_apply_of_mem ℝ h v).trans
      (L.continuousLinearMapAt_apply_of_mem ℂ h v).symm
  rw [e,e,map_smul]

omit [∀ x,IsTopologicalAddGroup (V x)] [∀ x,ContinuousSMul ℂ (V x)]
    [∀ x,ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] in
theorem symm_smul (h : x ∈ (trivializationAt F V p).baseSet) (z : ℂ) (v : F) :
    (trivializationAt F V p).symmL ℝ x (z • v) =
      z • (trivializationAt F V p).symmL ℝ x v := by
  let L := trivializationAt F V p
  have e (v : F) : L.symmL ℝ x v = L.symmL ℂ x v :=
    (L.symmL_apply h v).trans (L.symmL_apply h v).symm
  rw [e,e,map_smul]

omit [∀ x,IsTopologicalAddGroup (V x)] [∀ x,ContinuousSMul ℝ (V x)] in
theorem project_chart (a : (y : X) → V y →L[ℝ] W y)
    (hf : x ∈ (trivializationAt F V p).baseSet)
    (hg : x ∈ (trivializationAt G W p).baseSet) :
    homAt F G (fun y ↦ project (a y)) p x = project (homAt F G a p x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [homAt_eval,project_apply,project_apply,homAt_eval,homAt_eval,map_smul,map_sub,
    chart_smul hg,symm_smul hf]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]

omit [∀ x,IsTopologicalAddGroup (V x)] [∀ x,ContinuousSMul ℝ (V x)] in
theorem complexPart_smooth {a : (y : X) → V y →L[ℝ] W y} (ha : SmoothHom H F G a) :
    SmoothHom H F G (fun y ↦ (complexPart (a y)).restrictScalars ℝ) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  change ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞ (homAt F G (fun y ↦ project (a y)) p) p
  have h := ha p
  rw [contMDiffAt_hom_bundle] at h
  have hd : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞ (homAt F G a p) p := h.2
  apply (project_smooth.comp_contMDiffAt hd).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _),
    (trivializationAt G W p).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)]
    with x hx hy
  exact project_chart a hx hy

variable [IsManifold 𝓘(ℝ,H) ∞ X] [FiniteDimensional ℝ H]
    [T2Space X] [SigmaCompactSpace X] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

theorem proposition_3_108_ii {b : (x : X) → V x →L[ℂ] W x}
    (hs : SmoothHom H F G (fun x ↦ (b x).restrictScalars ℝ)) (hb : ∀ x,Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℂ] V x, SmoothHom H G F (fun x ↦ (S x).restrictScalars ℝ) ∧
      (∀ x, (b x).comp (S x) = ContinuousLinearMap.id ℂ (W x)) ∧
      ∀ x, IsCompl (b x).toLinearMap.ker (S x).toLinearMap.range := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have : FiniteDimensional ℝ G := Module.Finite.trans ℂ G
  obtain ⟨a,ha,hr⟩ := split_surjection hs hb
  have e (x : X) (w : W x) : b x (complexPart (a x) w) = w :=
    complexPart_right (b x) (a x) (fun v ↦ congrArg (fun L : W x →L[ℝ] W x ↦ L v) (hr x)) w
  exact ⟨fun x ↦ complexPart (a x),complexPart_smooth ha,
    fun x ↦ ContinuousLinearMap.ext (e x),fun x ↦ complement _ _ (e x)⟩

end ANNS.ChapterII.Splitting
