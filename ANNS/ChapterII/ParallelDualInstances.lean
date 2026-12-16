module

public import ANNS.ChapterII.LocalDRDualMap
public import ANNS.ChapterII.FrameGaugeCurrents

/-! # ANNS II.3.65, II.3.73, II.3.83. Direct typeclass paths for smooth and LF test spaces of varying ranks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open Bundle
open scoped ContDiff Manifold

open BundleConnection NativeGeometricCurrents FlatBundleCurrents

variable {E : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)


local instance currentInst1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance currentInst2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance currentInst3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance currentInst4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance currentInst5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance currentInst6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance currentInst7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance currentInst8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance currentInst9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance currentInst10 : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance currentInst11 : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance currentInst12 : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance currentInst13 : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance


variable (K : CompactExhaustion M)
local instance currentInst14 : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance currentInst15 : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance currentInst16 : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance currentInst17 : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance currentInst18 : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance

end ANNS.ChapterII.LocalDeRham.LinearPull
