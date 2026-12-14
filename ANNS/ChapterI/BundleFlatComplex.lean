module

public import ANNS.ChapterI.BundleConnectionCurrents

/-! # The actual flat connection complex in parallel bundle frames

An atlas with locally constant transitions gives zero connection matrices.
More generally, any constructed connection atlas whose matrices vanish in
its parallel frames has square-zero exterior covariant derivative on the
actual, possibly nontrivial bundle. No square-zero operator is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

local instance instBundleFlatComplex1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatComplex2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatComplex3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatComplex4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance instBundleFlatComplex5 : NormedAddCommGroup ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleFlatComplex6 : NormedSpace ℝ ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleFlatComplex7 : NormedSpace ℂ ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleFlatComplex8 : NormedAddCommGroup (ConnectionForms.OneForm E ((Fin r → ℂ) →L[ℂ] ℂ)) := inferInstance
local instance instBundleFlatComplex9 : NormedSpace ℂ (ConnectionForms.OneForm E ((Fin r → ℂ) →L[ℂ] ℂ)) := inferInstance

def ParallelFrames (Γ : Atlas A) : Prop := ∀ j y,y ∈ (A.chart j).target → Γ.matrix j y=0

def zeroAtlas
    (hflat : ∀ j k y,y ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source →
      fderiv ℝ (A.coefficientCover.dualFrameChange A.coefficientCover j k) y=0) : Atlas A where
  matrix _ _ := 0
  smooth _ := contDiffOn_const
  gauge j k y hy u := by
    rw [hflat j k y hy]
    simp

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem zeroAtlas_parallel
    (hflat : ∀ j k y,y ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source →
      fderiv ℝ (A.coefficientCover.dualFrameChange A.coefficientCover j k) y=0) :
    ParallelFrames A (zeroAtlas A hflat) := fun _ _ _ ↦ rfl

variable (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

include hΓ in
omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localD_parallel {p : ℕ} (η : Section (E := E) (B := B) p) (j : A.Index)
    {y : E} (hy : y ∈ (A.chart j).target) :
    localD A Γ η j y=extDeriv (coordinate A η j) y := by
  change extDeriv (coordinate A η j) y+ConnectionForms.action E _ p _ (Γ.matrix j y)=_
  rw [hΓ j y hy,map_zero,add_zero]

include hΓ in
theorem smoothD_square_parallel {p : ℕ} (f : Forms A p) : smoothD A Γ (smoothD A Γ f)=0 := by
  apply forms_ext A
  intro j y hy
  rw [map_zero,coordinateCLM_apply A j hy,smoothD_coordinate A Γ _ j hy,
    localD_parallel A Γ hΓ _ j hy]
  have heq : coordinate A ((A.formCover (Fin (p+1))).glue (smoothD A Γ f)) j =ᶠ[𝓝 y]
      extDeriv (coordinate A ((A.formCover (Fin p)).glue f) j) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
    rw [smoothD_coordinate A Γ f j hz,localD_parallel A Γ hΓ _ j hz]
  rw [heq.extDeriv_eq]
  exact extDeriv_extDeriv_apply ((coordinate_smooth A f j).contDiffAt
    ((A.chart j).open_target.mem_nhds hy)) (by simp)

include hΓ in
theorem smoothDCLM_square_parallel (p : ℕ) :
    (smoothDCLM (p := p+1) A Γ).comp (smoothDCLM (p := p) A Γ)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  exact smoothD_square_parallel A Γ hΓ f

include hΓ in
theorem compactCurrentD_square_parallel (p q : ℕ)
    (T : StrongDual ℂ (Forms A (p+2))) :
    compactCurrentD (p := p) A Γ (q+1) (compactCurrentD (p := p+1) A Γ q T)=0 := by
  ext f
  rw [compactCurrentD_apply,compactCurrentD_apply]
  change (-1 : ℂ)^(q+2)*((-1 : ℂ)^(q+1)*T (smoothD A Γ (smoothD A Γ f)))=0
  rw [smoothD_square_parallel A Γ hΓ,map_zero,mul_zero,mul_zero]

end ANNS.BundleConnection
