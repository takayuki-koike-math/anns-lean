module

public import ANNS.ChapterI.SmoothBundleTestTopology
public import ANNS.ChapterI.StrongDualTopology
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Radon measures as continuous functionals, ANNS I.8.18

Scalar smooth functions are actual sections of the trivial complex line bundle.
On each compact support the integral is controlled by the uniform norm, with
constant μ(K). The proved LF universal property then gives a continuous complex
linear functional. Local finiteness of the measure suffices for this assertion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (C : CoordinateCover (E := E) (r := 1) (Trivial M (Fin 1 → ℂ)))

def scalarFunction (f : C.compatible) : C(M,ℂ) where
  toFun x := C.glue f x 0
  continuous_toFun := (continuous_apply 0).comp
    ((Trivial.homeomorphProd M (Fin 1 → ℂ)).continuous.snd.comp (C.glue_contMDiff f).continuous)

def scalarEvaluation (x : M) : C.compatible →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 0).comp (C.globalEvaluation x)

theorem scalarFunction_injective : Injective C.scalarFunction := by
  intro f g h
  apply C.glue_injective
  funext x i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact congrArg (fun s : C(M,ℂ) ↦ s x) h

def scalarCompactLM (L : Compacts M) : C.compatible →ₗ[ℂ] C(L,ℂ) where
  toFun f := ⟨fun x ↦ C.scalarFunction f x.val,(C.scalarFunction f).continuous.comp continuous_subtypeVal⟩
  map_add' f g := by
    ext x
    exact map_add (C.scalarEvaluation x.val) f g
  map_smul' a f := by
    ext x
    exact map_smul (C.scalarEvaluation x.val) a f

/-- Restriction to a compact set is continuous into the actual uniform norm. -/
def scalarCompact (L : Compacts M) : C.compatible →L[ℂ] C(L,ℂ) where
  toLinearMap := C.scalarCompactLM L
  cont := by
    apply FrechetClosedGraph.continuous_of_graph_closed ((C.scalarCompactLM L).restrictScalars ℝ)
    have hc : IsClosed {z : C.compatible × C(L,ℂ) | ∀ x : L,z.2 x=C.scalarEvaluation x.val z.1} := by
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_eq
        ((show Continuous (fun f : C(L,ℂ) ↦ f x) from continuous_eval_const x).comp continuous_snd)
        ((C.scalarEvaluation x.val).continuous.comp continuous_fst)
    convert hc using 1
    ext z
    change (z.2=C.scalarCompactLM L z.1) ↔ ∀ x : L,z.2 x=C.scalarEvaluation x.val z.1
    exact ⟨fun h x ↦ congrArg (fun g : C(L,ℂ) ↦ g x) h,fun h ↦ ContinuousMap.ext h⟩

theorem scalar_zero_of_supported {L : Set M} (f : C.compatible) (hf : f ∈ C.supported L)
    (x : M) (hx : x ∉ L) : C.scalarFunction f x=0 :=
  congrFun (hf x hx) 0

variable [T2Space M]

theorem scalar_hasCompactSupport (f : C.compactSections) : HasCompactSupport (C.scalarFunction f.val) := by
  obtain ⟨L,hL,hf⟩ := f.property
  apply hL.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hL.isClosed
  intro x hx
  by_contra hn
  exact hx (C.scalar_zero_of_supported f.val hf x hn)

variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsLocallyFiniteMeasure μ]

theorem scalar_integrable (f : C.compactSections) : Integrable (C.scalarFunction f.val) μ :=
  (C.scalarFunction f.val).continuous.integrable_of_hasCompactSupport (C.scalar_hasCompactSupport f)

def measureIntegralLM (K : CompactExhaustion M) : C.TestSpace K →ₗ[ℂ] ℂ where
  toFun f := ∫ x,C.scalarFunction f.val x ∂μ
  map_add' f g := by
    change (∫ x,C.scalarEvaluation x (f.val+g.val) ∂μ) = _
    simp only [map_add]
    exact integral_add (C.scalar_integrable μ f) (C.scalar_integrable μ g)
  map_smul' a f := by
    change (∫ x,C.scalarEvaluation x (a • f.val) ∂μ) = _
    simp only [map_smul]
    exact integral_smul a (C.scalarFunction f.val)

/-- The exact order-zero estimate on each compact support. -/
theorem measureIntegral_bound (K : CompactExhaustion M) (n : ℕ) (f : C.supported (K n)) :
    ‖C.measureIntegralLM μ K (C.stageInclusion K n f)‖ ≤
      μ.real (K n) * ‖C.scalarCompact ⟨K n,K.isCompact n⟩ f.val‖ := by
  let : IsFiniteMeasure (μ.restrict (K n)) := ⟨by simpa using (K.isCompact n).measure_lt_top⟩
  change ‖∫ x,C.scalarFunction f.val x ∂μ‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (C.scalar_zero_of_supported f.val f.property)]
  have hb : ∀ᵐ x ∂μ.restrict (K n), ‖C.scalarFunction f.val x‖ ≤
      ‖C.scalarCompact ⟨K n,K.isCompact n⟩ f.val‖ := by
    filter_upwards [ae_restrict_mem (K.isCompact n).measurableSet] with x hx
    exact (C.scalarCompact ⟨K n,K.isCompact n⟩ f.val).norm_coe_le_norm ⟨x,hx⟩
  simpa only [Measure.real,Measure.restrict_apply_univ,mul_comm] using
    norm_integral_le_of_norm_le_const hb

/-- I.8.18: a locally finite Borel measure gives a continuous complex linear functional. -/
def measureCurrent (K : CompactExhaustion M) : C.TestSpace K →L[ℂ] ℂ where
  toLinearMap := C.measureIntegralLM μ K
  cont := by
    apply (C.testSpace_continuous_iff K (C.measureIntegralLM μ K)).mpr
    intro n
    let T := (C.measureIntegralLM μ K).comp (C.stageLM K n)
    let L : Compacts M := ⟨K n,K.isCompact n⟩
    let R := (C.scalarCompact L).comp (C.supported (K n)).subtypeL
    let q : Seminorm ℂ (C.supported (K n)) :=
      (μ (K n)).toNNReal • (normSeminorm ℂ C(L,ℂ)).comp R.toLinearMap
    apply (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp T
    intro _
    apply Seminorm.continuous_of_le (q := q)
    · change Continuous (fun f ↦ μ.real (K n) * ‖R f‖)
      exact continuous_const.mul (continuous_norm.comp R.continuous)
    · intro f
      exact C.measureIntegral_bound μ K n f

theorem measureCurrent_apply (K : CompactExhaustion M) (f : C.TestSpace K) :
    C.measureCurrent μ K f = ∫ x,C.scalarFunction f.val x ∂μ := rfl

/-- The current space in top degree, with the specified strong dual topology. -/
abbrev ScalarCurrents (K : CompactExhaustion M) := StrongDual ℂ (C.TestSpace K)

def radonCurrent (K : CompactExhaustion M) : C.ScalarCurrents K := C.measureCurrent μ K

theorem measureCurrent_changeCover
    (D : CoordinateCover (E := E) (r := 1) (Trivial M (Fin 1 → ℂ)))
    (K L : CompactExhaustion M) (f : C.TestSpace K) :
    D.measureCurrent μ L (C.testSpaceChangeCover D K L f) = C.measureCurrent μ K f := by
  simp only [measureCurrent_apply]
  congr 1
  funext x
  exact congrArg (fun s : ∀ x : M, Trivial M (Fin 1 → ℂ) x ↦ s x 0)
    (C.testSpaceChangeCover_preserves_section D K L f)

end ANNS.SmoothBundle.CoordinateCover
