module

public import ANNS.ChapterI.NativeOpenRegularCurrent
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris

/-! # Local native integration is linear and commutes with restriction

The functional is independent of the compact exhaustion used in its
construction. On the whole manifold it is exactly the previously defined
intrinsic integration current, under the proved LF equivalence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeRegularCurrent
open BundleConnection.Primal ExteriorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {p q : ℕ} (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

local instance (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin k) x) := fun _ ↦ inferInstance

variable (K : CompactExhaustion M) (U : Opens M)

def openCurrentLM : Open.Space A U p →ₗ[ℂ]
    StrongDual ℂ ((A.formCover (Fin q)).OpenTestSpace U) where
  toFun := openCurrent A b μ O K U
  map_add' α β := by
    apply ContinuousLinearMap.ext
    intro f
    let C := A.formCover (Fin q)
    let L := C.openCarrier U f
    have hLU := C.openCarrier_inside U f
    have hf := C.openCarrier_supported U f
    change openValue A b μ O K U (α+β) f=openValue A b μ O K U α f+openValue A b μ O K U β f
    rw [openValue_eq_extension A b μ O K U (α+β) f L hLU hf,
      openValue_eq_extension A b μ O K U α f L hLU hf,
      openValue_eq_extension A b μ O K U β f L hLU hf,map_add,map_add]
    rfl
  map_smul' z α := by
    apply ContinuousLinearMap.ext
    intro f
    let C := A.formCover (Fin q)
    let L := C.openCarrier U f
    have hLU := C.openCarrier_inside U f
    have hf := C.openCarrier_supported U f
    change openValue A b μ O K U (z • α) f=z • openValue A b μ O K U α f
    rw [openValue_eq_extension A b μ O K U (z • α) f L hLU hf,
      openValue_eq_extension A b μ O K U α f L hLU hf,map_smul,map_smul]
    rfl

theorem openCurrent_change_exhaustion (L : CompactExhaustion M) (α : Open.Space A U p) :
    openCurrent A b μ O K U α=openCurrent A b μ O L U α := by
  apply ContinuousLinearMap.ext
  intro f
  let C := A.formCover (Fin q)
  rw [openCurrent_apply A b μ O K U α f (C.openCarrier U f)
      (C.openCarrier_inside U f) (C.openCarrier_supported U f),
    openCurrent_apply A b μ O L U α f (C.openCarrier U f)
      (C.openCarrier_inside U f) (C.openCarrier_supported U f)]

theorem openCurrent_top (α : Open.Space A ⊤ p) :
    openCurrent A b μ O K ⊤ α=
      (regularLM A b μ O K (Open.globalEquiv A p α)).comp
        ((A.formCover (Fin q)).openTopEquiv K).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro f
  let C := A.formCover (Fin q)
  rw [openCurrent_apply A b μ O K ⊤ α f (C.openCarrier ⊤ f)
    (C.openCarrier_inside ⊤ f) (C.openCarrier_supported ⊤ f)]
  change _=regularLM A b μ O K (Open.globalEquiv A p α) (C.openTopEquiv K f)
  rw [regularLM_apply A b μ O K _ _ (C.openCarrier ⊤ f) (C.openCarrier_supported ⊤ f)]
  rfl

theorem openCurrent_restriction (V : Opens M) (h : U ≤ V) (α : Open.Space A V p) :
    openCurrent A b μ O K U (Open.restriction A U V h α)=
      BundleOpenCurrent.restriction (A.formCover (Fin q)) U V h (openCurrent A b μ O K V α) := by
  apply ContinuousLinearMap.ext
  intro f
  let C := A.formCover (Fin q)
  let L := C.openCarrier U f
  have hLU := C.openCarrier_inside U f
  have hf := C.openCarrier_supported U f
  change openCurrent A b μ O K U (Open.restriction A U V h α) f=
    openCurrent A b μ O K V α (C.openInclusion U V h f)
  rw [openCurrent_apply A b μ O K U _ f L hLU hf,
    openCurrent_apply A b μ O K V α (C.openInclusion U V h f) L (hLU.trans h) hf]
  exact integral_congr_on_support A b μ O _ α.val f.val L hf
    (fun _ hx ↦ Open.restriction_apply A U V h α (hLU hx))

theorem openCurrent_difference (V : Opens M) (α : Open.Space A U p × Open.Space A V p) :
    openCurrent A b μ O K (U ⊓ V) (Open.difference A U V p α)=
      BundleOpenCurrent.difference (A.formCover (Fin q)) U V
        (openCurrent A b μ O K U α.1,openCurrent A b μ O K V α.2) := by
  change openCurrentLM A b μ O K (U ⊓ V)
    (Open.restriction A (U ⊓ V) U inf_le_left α.1-Open.restriction A (U ⊓ V) V inf_le_right α.2)=_
  rw [map_sub]
  change openCurrent A b μ O K (U ⊓ V) (Open.restriction A (U ⊓ V) U inf_le_left α.1)-
    openCurrent A b μ O K (U ⊓ V) (Open.restriction A (U ⊓ V) V inf_le_right α.2)=_
  rw [openCurrent_restriction,openCurrent_restriction]
  rfl

end ANNS.NativeRegularCurrent
