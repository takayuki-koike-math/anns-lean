module

public import ANNS.ChapterI.NativePairingNondegenerate

/-! # No invisible cohomology classes at a directed union of open sets

Extension by zero of closed tests and separation on the left reduce the
question to the compact support of a single representative. -/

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

local instance compactDetectModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance compactDetectModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance compactDetectModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance compactDetectFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance compactDetectOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance compactDetectOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance compactDetectOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance compactDetectPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance compactDetectPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

open NativeOpenFlat NonnegativeCohomology

omit [SigmaCompactSpace M] in
theorem testClass_from_support (W : Opens M) (q : ℕ)
    (y : NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W q) :
    ∃ L : Set M, IsCompact L ∧ L ⊆ W ∧ ∀ U : Opens M, ∀ h : U ≤ W, L ⊆ U →
      ∃ z, NativeOpenCurrents.testCohomologyInclusion A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U W h q z=y := by
  refine Quotient.inductionOn y ?_
  intro η
  obtain ⟨L,hL,hη⟩ := η.val.property
  refine ⟨L,L.isCompact,hL,?_⟩
  intro U h hLU
  let ξ : OpenTests A U q := ⟨η.val.val,L,hLU,hη⟩
  have hc' : NativeOpenCompact.d A (c.nativeConnection hc A) U q ξ=0 := by
    apply (A.formCover (Fin (q+1))).openInclusion_injective U W h
    rw [map_zero]
    exact η.property
  refine ⟨classOf _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U) q ⟨ξ,hc'⟩,?_⟩
  rfl

include O K in
theorem zero_of_compact_restrictions (W : Opens M) (p : ℕ)
    (x : NativeOpenFlat.Cohomology c hc A W p)
    (h : ∀ L : Set M, IsCompact L → L ⊆ W → ∃ U : Opens M, ∃ hU : U ≤ W,
      L ⊆ U ∧ cohomologyRestriction c hc A U W hU p x=0) : x=0 := by
  by_cases hp : p≤n
  · apply (openPoincarePairing_left_zero c hc A O K W p (n-p) (by omega) x).mp
    intro y
    obtain ⟨L,hL,hLW,hy⟩ := testClass_from_support c hc A W (n-p) y
    obtain ⟨U,hU,hLU,hx⟩ := h L hL hLW
    obtain ⟨z,rfl⟩ := hy U hU hLU
    rw [← openPoincarePairing_restriction,hx,map_zero]
    rfl
  · let := primalSpace_above c hc A W p (by omega)
    exact Subsingleton.elim _ _

end ANNS.NativeFixedIntegration
