module

public import ANNS.ChapterII.LocalDRTestFactor
public import ANNS.ChapterI.BundleCompactCurrentEquiv

/-! # ANNS II.3.65, II.3.73. On compact bases restriction is the signed equivalence of Chapter I. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Bundle
open scoped ContDiff Manifold

namespace DualComplex
open BundleConnection NativeGeometricCurrents FlatBundleCurrents

variable {E : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)
local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance


variable (K : CompactExhaustion M)

local instance : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance


open ContinuousDualComplex


variable [CompactSpace M]

theorem onFull_compact (p : ℕ)
    (x : ContinuousDualComplex.Cohomology (fun p ↦ smoothDCLM (p := p) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ) p) :
    onFull A Γ hΓ K p x = compactBaseCohomologyEquiv A Γ hΓ K p x := by
  obtain ⟨t,rfl⟩ := classOf_surjective _ _ _ x
  rfl

theorem forgetMap_compact (hn : Module.finrank ℝ E = n) (p q : ℕ) (h : (n : ℤ)-p=q)
    (x : CompactGeometricCohomology A Γ hΓ n q) :
    (HomologicalComplex.homologyMap (forgetMap A Γ hΓ n K) q).hom x =
      compactBaseGeometricEquiv A Γ hΓ K n p q h x := by
  have ht : Subsingleton ((compactGeometricComplex A Γ hΓ n).X (-1)) :=
    below A Γ hΓ n hn
  obtain ⟨z,rfl⟩ := IntegerCochain.homologyClass_surjective (compactGeometricComplex A Γ hΓ n) q x
  rw [compactBaseGeometricEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.eq_symm_apply]
  exact (unsigned_forget A Γ hΓ n K p q h z).trans (onFull_compact A Γ hΓ K p _)

end DualComplex

end ANNS.ChapterII.LocalDeRham
