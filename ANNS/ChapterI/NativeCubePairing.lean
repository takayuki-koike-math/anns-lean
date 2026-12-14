module

public import ANNS.ChapterI.NativeCompactDiffeomorphicCube
public import ANNS.ChapterI.NativeGeneralPoincarePairing
public import ANNS.ChapterI.NativeDiffeomorphicCubeIntegration

/-! # Local Poincaré duality for the integral itself on diffeomorphic cubes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance cubePairModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubePairModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubePairModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubePairFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance cubePairOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubePairOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubePairOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubePairPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance cubePairPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

theorem openPoincarePairing_zero_injective :
    Injective (openPoincarePairing c hc A O K U 0 n (by omega)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro α β h
  have ht := NativeOpenCurrents.openTests_subsingleton A U (n+1) (by simp)
  have he : α.val=β.val := by
    apply NativeRegularCurrent.openCurrent_injective A (orderedBasis n 0 n (by omega)) volume O K U
    apply ContinuousLinearMap.ext
    intro η
    exact LinearMap.congr_fun h (NonnegativeCohomology.classOf _
      (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U)
      n ⟨η,Subsingleton.elim _ _⟩)
  rw [show α=β from Subtype.ext he]

variable (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : LocalDiffeomorphism.source e=Primal.Open.domain A U j)
    (ht : LocalDiffeomorphism.target e=CompactCube.standardDomain n)

include hU he hi hs ht in
theorem cube_zero_pairing_bijective :
    Bijective (openPoincarePairing c hc A O K U 0 n (by omega)) := by
  let a := NativeOpenFlat.diffeomorphicCubeZeroEquiv c hc A U j hU e he hi hs ht
  let b₀ := NativeOpenCompact.diffeomorphicCubeTopEquiv c hc A U j hU e he hi hs ht
  let b₁ : NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U n ≃ₗ[ℂ]
      Module.Dual ℂ (Fin r → ℂ) := b₀.trans LinearMap.toContinuousLinearMap.symm
  let b := b₁.symm.dualMap.trans (Module.evalEquiv ℂ (Fin r → ℂ)).symm
  let L : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    b.toLinearMap.comp ((openPoincarePairing c hc A O K U 0 n (by omega)).comp a.symm.toLinearMap)
  have hL : Injective L := b.injective.comp ((openPoincarePairing_zero_injective c hc A O K U).comp a.symm.injective)
  have hsL : Surjective L := LinearMap.injective_iff_surjective.mp hL
  refine ⟨openPoincarePairing_zero_injective c hc A O K U,?_⟩
  intro z
  obtain ⟨v,hv⟩ := hsL (b z)
  exact ⟨a.symm v,b.injective hv⟩

include hU he hi hs ht in
theorem cube_pairing_bijective (p q : ℕ) (h : p+q=n) :
    Bijective (openPoincarePairing c hc A O K U p q h) := by
  cases p with
  | zero =>
    have hq : q=n := by omega
    subst q
    exact cube_zero_pairing_bijective c hc A O K U j hU e he hi hs ht
  | succ p =>
    let : Subsingleton (NativeOpenFlat.Cohomology c hc A U (p+1)) :=
      NativeOpenFlat.diffeomorphicCube_positive c hc A U j hU e he hi hs ht p
    let : Subsingleton (NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U q) :=
      NativeOpenCompact.diffeomorphicCube_off_top c hc A U j hU e he hi hs ht q (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

end ANNS.NativeFixedIntegration
