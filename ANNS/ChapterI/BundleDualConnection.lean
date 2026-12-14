module

public import ANNS.ChapterI.BundlePrimalTransitions
public import ANNS.ChapterI.BundleConnectionCurrents

/-! # Constructing the dual connection of an actual bundle connection atlas

Only the primal matrix gauge law is supplied. Differentiation of the actual
inverse frame identity proves the dual gauge law, giving a global continuous
dual test connection and its signed current transpose.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.BundleConnection
open ConnectionForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

local instance instBundleDualConnectionDualGroup : NormedAddCommGroup ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleDualConnectionDualReal : NormedSpace ℝ ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleDualConnectionDualComplex : NormedSpace ℂ ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleDualConnectionOneGroup : NormedAddCommGroup (OneForm E (Fin r → ℂ)) := inferInstance
local instance instBundleDualConnectionOneReal : NormedSpace ℝ (OneForm E (Fin r → ℂ)) := inferInstance
local instance instBundleDualConnectionDualOneGroup :
    NormedAddCommGroup (OneForm E ((Fin r → ℂ) →L[ℂ] ℂ)) := inferInstance
local instance instBundleDualConnectionDualOneReal :
    NormedSpace ℝ (OneForm E ((Fin r → ℂ) →L[ℂ] ℂ)) := inferInstance
local instance instBundleDualConnectionModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleDualConnectionModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleDualConnectionModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleDualConnectionFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

/-- Ordinary local matrix data for a smooth connection on the primal coefficient bundle. -/
structure PrimalAtlas where
  matrix : A.Index → E → OneForm E (Fin r → ℂ)
  smooth : ∀ j,ContDiffOn ℝ ∞ (matrix j) (A.chart j).target
  gauge : ∀ j k y,y ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source → ∀ u,
    fderiv ℝ (A.coefficientCover.frameChange A.coefficientCover j k) y u+
      (matrix j y u).comp (A.coefficientCover.frameChange A.coefficientCover j k y)=
      (A.coefficientCover.frameChange A.coefficientCover j k y).comp
        (matrix k (A.coefficientCover.mixedTransition A.coefficientCover j k y)
          (fderiv ℝ (A.coefficientCover.mixedTransition A.coefficientCover j k) y u))

def dualAtlas (Γ : PrimalAtlas A) : Atlas A where
  matrix j y := dualOneForm E (Fin r → ℂ) (Γ.matrix j y)
  smooth j := (dualOneForm E (Fin r → ℂ)).contDiff.comp_contDiffOn (Γ.smooth j)
  gauge j k y hy u := by
    let C := A.coefficientCover
    let e := C.mixedTransition C j k
    let g := C.frameChange C j k
    let h := C.reverseFrameChange C j k
    have hg := ((C.frameChange_smooth C j k).differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds hy)
    have hh := ((C.reverseFrameChange_smooth C j k).differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds hy)
    have hleft : (fun z ↦ (h z).comp (g z)) =ᶠ[𝓝 y] (fun _ ↦ ContinuousLinearMap.id ℂ (Fin r → ℂ)) := by
      filter_upwards [e.open_source.mem_nhds hy] with z hz
      exact C.reverse_comp_frameChange C j k hz
    exact dual_gauge E (Fin r → ℂ) g h hg hh hleft (C.frameChange_comp_reverse C j k hy)
      (Γ.matrix j y) ((Γ.matrix k (e y)).comp (fderiv ℝ e y)) (Γ.gauge j k y hy) u

theorem dualAtlas_matrix (Γ : PrimalAtlas A) (j : A.Index) (y u : E)
    (ℓ : (Fin r → ℂ) →L[ℂ] ℂ) (v : Fin r → ℂ) :
    (dualAtlas A Γ).matrix j y u ℓ v= -ℓ (Γ.matrix j y u v) := rfl

def compactCurrentConnection (Γ : PrimalAtlas A) (q : ℕ) :
    StrongDual ℂ (Forms A (p+1)) →L[ℂ] StrongDual ℂ (Forms A p) :=
  compactCurrentD A (dualAtlas A Γ) q

theorem compactCurrentConnection_apply (Γ : PrimalAtlas A) (q : ℕ)
    (T : StrongDual ℂ (Forms A (p+1))) (f : Forms A p) :
    compactCurrentConnection A Γ q T f=(-1 : ℂ)^(q+1)*T (smoothDCLM A (dualAtlas A Γ) f) := rfl

variable [T2Space M]

def currentConnection (Γ : PrimalAtlas A) (K : CompactExhaustion M) (q : ℕ) :
    StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K) →L[ℂ]
      StrongDual ℂ ((A.formCover (Fin p)).TestSpace K) :=
  currentD A (dualAtlas A Γ) K q

theorem currentConnection_apply (Γ : PrimalAtlas A) (K : CompactExhaustion M) (q : ℕ)
    (T : StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K))
    (f : (A.formCover (Fin p)).TestSpace K) :
    currentConnection A Γ K q T f=(-1 : ℂ)^(q+1)*T (testDCLM A (dualAtlas A Γ) K f) := rfl

end ANNS.BundleConnection
