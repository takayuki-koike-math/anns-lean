module

public import ANNS.ChapterI.NativeRegularCurrentLinear
public import ANNS.ChapterI.BundleOpenCarrier

/-! # I.8.53: integration of local native forms on actual LF tests

Cutoff extension near each compact support defines the functional, and
locality identifies it with the intrinsic integral of the original form.
Stagewise continuity proves genuine LF continuity. The local form is only
required to be smooth on its open domain, including at no boundary point.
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

def openValue (α : Open.Space A U p) (f : (A.formCover (Fin q)).OpenTestSpace U) : ℂ :=
  regularLM A b μ O K
    (Open.compactExtension A U ((A.formCover (Fin q)).openCarrier U f)
      ((A.formCover (Fin q)).openCarrier_inside U f) p α)
    ((A.formCover (Fin q)).openToGlobal K U f)

theorem openValue_eq_extension (α : Open.Space A U p)
    (f : (A.formCover (Fin q)).OpenTestSpace U) (L : Compacts M) (hLU : (L : Set M) ⊆ U)
    (hf : f.val ∈ (A.formCover (Fin q)).supported L) :
    openValue A b μ O K U α f=
      regularLM A b μ O K (Open.compactExtension A U L hLU p α)
        ((A.formCover (Fin q)).openToGlobal K U f) := by
  apply regularLM_locality A b μ O K _ _ _ ((A.formCover (Fin q)).openCarrier U f)
    ((A.formCover (Fin q)).openCarrier_supported U f)
  intro x hx
  rw [Open.compactExtension_on A U _ _ p α hx,
    Open.compactExtension_on A U L hLU p α ((A.formCover (Fin q)).openCarrier_subset U f L hf hx)]

theorem openValue_integral (α : Open.Space A U p)
    (f : (A.formCover (Fin q)).OpenTestSpace U) (L : Compacts M) (hLU : (L : Set M) ⊆ U)
    (hf : f.val ∈ (A.formCover (Fin q)).supported L) :
    openValue A b μ O K U α f=
      A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue f.val) μ O L := by
  rw [openValue_eq_extension A b μ O K U α f L hLU hf,
    regularLM_apply A b μ O K _ _ L hf]
  exact integral_congr_on_support A b μ O _ α.val f.val L hf
    (fun _ hx ↦ Open.compactExtension_on A U L hLU p α hx)

def openTestLM (α : Open.Space A U p) : (A.formCover (Fin q)).OpenTestSpace U →ₗ[ℂ] ℂ where
  toFun := openValue A b μ O K U α
  map_add' f g := by
    let C := A.formCover (Fin q)
    let L := C.openCarrier U f ⊔ C.openCarrier U g
    have hLU : (L : Set M) ⊆ U := union_subset (C.openCarrier_inside U f) (C.openCarrier_inside U g)
    have hf : f.val ∈ C.supported L := fun x hx ↦ C.openCarrier_supported U f x (fun h ↦ hx (Or.inl h))
    have hg : g.val ∈ C.supported L := fun x hx ↦ C.openCarrier_supported U g x (fun h ↦ hx (Or.inr h))
    rw [openValue_eq_extension A b μ O K U α (f+g) L hLU ((C.supported L).add_mem hf hg),
      openValue_eq_extension A b μ O K U α f L hLU hf,
      openValue_eq_extension A b μ O K U α g L hLU hg,map_add,map_add]
  map_smul' z f := by
    let C := A.formCover (Fin q)
    let L := C.openCarrier U f
    have hLU := C.openCarrier_inside U f
    have hf := C.openCarrier_supported U f
    rw [openValue_eq_extension A b μ O K U α (z • f) L hLU ((C.supported L).smul_mem z hf),
      openValue_eq_extension A b μ O K U α f L hLU hf,map_smul,map_smul]
    rfl

def openCurrent (α : Open.Space A U p) : StrongDual ℂ ((A.formCover (Fin q)).OpenTestSpace U) where
  toLinearMap := openTestLM A b μ O K U α
  cont := by
    apply ((A.formCover (Fin q)).openTest_continuous_iff U (openTestLM A b μ O K U α)).mpr
    intro L
    have h := (regularLM A b μ O K (Open.compactExtension A U L.val L.property p α)).continuous.comp
      (((A.formCover (Fin q)).openToGlobal K U).continuous.comp
        ((A.formCover (Fin q)).openStageInclusion U L).continuous)
    apply h.congr
    intro f
    exact (openValue_eq_extension A b μ O K U α
      ((A.formCover (Fin q)).openStageInclusion U L f) L.val L.property f.property).symm

theorem openCurrent_apply (α : Open.Space A U p)
    (f : (A.formCover (Fin q)).OpenTestSpace U) (L : Compacts M) (hLU : (L : Set M) ⊆ U)
    (hf : f.val ∈ (A.formCover (Fin q)).supported L) :
    openCurrent A b μ O K U α f=
      A.coefficientCover.formIntegral b α.val ((A.formCover (Fin q)).glue f.val) μ O L :=
  openValue_integral A b μ O K U α f L hLU hf

end ANNS.NativeRegularCurrent
