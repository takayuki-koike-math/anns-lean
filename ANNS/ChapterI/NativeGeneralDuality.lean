module

public import ANNS.ChapterI.NativeAlgebraicDescent
public import ANNS.ChapterI.NativeCubePairing
public import ANNS.ChapterI.NativeGeneralIntegration

/-! # I.8.49 and I.8.53. Poincaré duality on arbitrary opens with flat coefficients

There is no finite-type hypothesis. Every algebraic functional on compactly
supported cohomology is integral against a unique ordinary class. -/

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

local instance openAlgDualModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance openAlgDualModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance openAlgDualModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance openAlgDualFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance openAlgDualOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance openAlgDualOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance openAlgDualOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance openAlgDualPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance openAlgDualPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

open NativeCechForms

theorem dualityOn_cube (W : Opens M) (hW : HasDiffeomorphicCubeChart c hc A W) :
    DualityOn c hc A O K W := by
  obtain ⟨j,hj,e,he,hi,hs,ht⟩ := hW
  exact fun p q h ↦ cube_pairing_bijective c hc A O K W j hj e he hi hs ht p q h

theorem dualityOn_chart (W : Opens M) (j : A.Index) (hW : (W : Set M) ⊆ (A.chart j).source) :
    DualityOn c hc A O K W := by
  have H := dualityOn_of_intersections c hc A O K (chartRectangleCover c hc A W j) (by
    intro p t
    rcases chartRectangleCover_good c hc A W j p t with h|h
    · rw [h]
      exact dualityOn_bot c hc A O K
    · exact dualityOn_cube c hc A O K _ h)
  rw [chartRectangleCover_ambient c hc A W j hW] at H
  exact H

theorem dualityOn_all_opens (W : Opens M) : DualityOn c hc A O K W := by
  have H := dualityOn_of_intersections c hc A O K (openChartCover c hc A W)
    (fun p t ↦ dualityOn_chart c hc A O K
      (intersection (openChartCover c hc A W) t) (t 0) (fun _ hx ↦ (hx 0).2))
  rw [openChartCover_ambient] at H
  exact H

theorem openPoincarePairing_bijective (W : Opens M) (p q : ℕ) (h : p+q=n) :
    Bijective (openPoincarePairing c hc A O K W p q h) :=
  dualityOn_all_opens c hc A O K W p q h

def openPoincareEquiv (W : Opens M) (p q : ℕ) (h : p+q=n) :
    NativeOpenFlat.Cohomology c hc A W p ≃ₗ[ℂ]
      Module.Dual ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) W q) :=
  LinearEquiv.ofBijective _ (openPoincarePairing_bijective c hc A O K W p q h)

theorem openPoincareEquiv_apply (W : Opens M) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A W p) :
    openPoincareEquiv c hc A O K W p q h x=openPoincarePairing c hc A O K W p q h x := rfl

def openCurrentEvaluationEquiv (W : Opens M) (p q : ℕ) (h : p+q=n) :
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) W q ≃ₗ[ℂ]
      Module.Dual ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) W q) :=
  (openGeneralIntegrationEquiv c hc A O K W p q h).symm.trans (openPoincareEquiv c hc A O K W p q h)

theorem openCurrentEvaluationEquiv_apply (W : Opens M) (p q : ℕ) (h : p+q=n)
    (T : NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) W q) :
    openCurrentEvaluationEquiv c hc A O K W p q h T=
      NativeOpenCurrents.evaluation A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) W q T := by
  obtain ⟨x,rfl⟩ := (openGeneralIntegrationEquiv c hc A O K W p q h).surjective T
  rw [openCurrentEvaluationEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

end ANNS.NativeFixedIntegration
