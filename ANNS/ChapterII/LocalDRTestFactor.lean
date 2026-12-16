module

public import ANNS.ChapterII.LocalDRTestInclusion

/-! # ANNS II.3.65, II.3.73. The restriction on continuous duals factors through the top open and the LF chart. -/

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

def onFull (p : ℕ) :=
  ContinuousDualComplex.cohomologyMap (testDifferential A Γ K)
    (fun p ↦ smoothDCLM (p := p) A Γ) (testDifferential_square A Γ hΓ K)
    (smoothDCLM_square_parallel A Γ hΓ) (testIncl A K) (testIncl_d A Γ K) p

def onOpen (p : ℕ) :=
  ContinuousDualComplex.cohomologyMap (openTestD A Γ ⊤)
    (fun p ↦ smoothDCLM (p := p) A Γ) (openTestD_comp A Γ hΓ ⊤)
    (smoothDCLM_square_parallel A Γ hΓ) (fun p ↦ (A.formCover (Fin p)).openTestForget ⊤)
    (fun _ _ ↦ rfl) p

theorem top_onOpen (p : ℕ)
    (x : ContinuousDualComplex.Cohomology (fun p ↦ smoothDCLM (p := p) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ) p) :
    NativeOpenCurrents.topCohomologyEquiv A Γ hΓ K p (onOpen A Γ hΓ p x) =
      onFull A Γ hΓ K p x := by
  obtain ⟨t,rfl⟩ := classOf_surjective _ _ _ x
  rfl

theorem unsigned_forget (p q : ℕ) (h : (n : ℤ)-p=q)
    (z : NonnegativeCohomology.cycles (IntegerCochain.d (compactGeometricComplex A Γ hΓ n)) q) :
    integerUnsignedEquivAt (testDifferential A Γ K) (testDifferential_square A Γ hΓ K) n p q h
        ((HomologicalComplex.homologyMap (forgetMap A Γ hΓ n K) q).hom
          (IntegerCochain.homologyClass _ q z)) =
      onFull A Γ hΓ K p (integerUnsignedEquivAt (fun p ↦ smoothDCLM (p := p) A Γ)
        (smoothDCLM_square_parallel A Γ hΓ) n p q h
          (IntegerCochain.homologyClass _ q z)) :=
  Transpose.unsigned_map (testDifferential A Γ K)
    (fun p ↦ smoothDCLM (p := p) A Γ) (testDifferential_square A Γ hΓ K)
    (smoothDCLM_square_parallel A Γ hΓ) (testIncl A K) (testIncl_d A Γ K) n p q h z


theorem unsigned_open (hn : Module.finrank ℝ E = n) (p q : ℕ) (h : p+q=n)
    (z : NonnegativeCohomology.cycles (IntegerCochain.d (compactGeometricComplex A Γ hΓ n)) q)
    (y : NonnegativeCohomology.cycles (IntegerCochain.d (NativeGeometricCurrents.complex A Γ hΓ n ⊤)) q)
    (hy : (restrictMap A Γ hΓ n).f q z.val = y.val) :
    nonnegativeUnsignedEquiv (openTestD A Γ ⊤) (openTestD_comp A Γ hΓ ⊤) n
      (fun k hk ↦ NativeOpenCurrents.openTests_subsingleton A ⊤ k (by rw [hn]; exact hk))
      p q h (NonnegativeCohomology.classOf _ (IntegerCochain.d_square _) q y) =
    onOpen A Γ hΓ p (integerUnsignedEquivAt (fun p ↦ smoothDCLM (p := p) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ) n p q (by omega)
        (IntegerCochain.homologyClass _ q z)) :=
  Transpose.unsigned_class (openTestD A Γ ⊤)
    (fun p ↦ smoothDCLM (p := p) A Γ) (openTestD_comp A Γ hΓ ⊤)
    (smoothDCLM_square_parallel A Γ hΓ) (fun p ↦ (A.formCover (Fin p)).openTestForget ⊤)
    (fun _ _ ↦ rfl) n (fun k hk ↦ NativeOpenCurrents.openTests_subsingleton A ⊤ k
      (by rw [hn]; exact hk)) p q h z y hy

end DualComplex

end ANNS.ChapterII.LocalDeRham
