module

public import ANNS.ChapterI.RegularDistributions
public import ANNS.ChapterI.SmoothRealDerivative

/-! # The smooth/test-function integral pairing in ANNS I.6.51(i)

On a fixed compact support the pairing factors through continuous
functions on a compact set, multiplication, and a bounded integral map.
This proves genuine joint continuity on every stage.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.Distribution.RealLine

variable (K : ANNS.SmoothFunctions.CompactCover (univ : Set ℝ))

/-- Restriction of a smooth function to a member of its compact exhaustion. -/
def smoothRestriction (j : ℕ) : ANNS.SmoothFunctions.Space isOpen_univ K →L[ℂ] C(K.sets j, ℂ) := by
  let r : ANNS.SmoothFunctions.Space isOpen_univ K →ₗ[ℂ] C(K.sets j, ℂ) :=
    { toFun f := ⟨fun x ↦ f.val x.val,
        (ANNS.SmoothFunctions.contDiff_real K f).continuous.comp continuous_subtypeVal⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨r, ?_⟩
  apply WithSeminorms.continuous_normedSpace_rng _ (ANNS.SmoothFunctions.withSeminorms isOpen_univ K) r
  refine ⟨{(j, 0)}, 1, ?_⟩
  intro f
  simp only [one_smul, Finset.sup_singleton, coe_normSeminorm, Seminorm.comp_apply]
  apply (ContinuousMap.norm_le _ (apply_nonneg _ f)).mpr
  intro x
  change ‖f.val x.val‖ ≤ ANNS.SmoothFunctions.seminorm isOpen_univ K (j, 0) f
  simpa only [norm_iteratedFDerivWithin_zero] using
    ANNS.SmoothFunctions.norm_jet_le_seminorm isOpen_univ K j 0 f x.property

/-- Uniform restriction is bounded by the global supremum norm. -/
def boundedRestriction (j : ℕ) : BoundedContinuousFunction ℝ ℂ →L[ℂ] C(K.sets j, ℂ) := by
  let r : BoundedContinuousFunction ℝ ℂ →ₗ[ℂ] C(K.sets j, ℂ) :=
    { toFun f := ⟨fun x ↦ f x.val, f.continuous.comp continuous_subtypeVal⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact r.mkContinuous 1 (fun f ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun x ↦ f.norm_coe_le_norm x.val))

/-- Restriction of a test function, continuous in the original LF topology. -/
def testRestriction (j : ℕ) : Tests →L[ℂ] C(K.sets j, ℂ) :=
  (boundedRestriction K j).comp (TestFunction.toBoundedContinuousFunctionCLM ℂ)

/-- Integration on the compact set, as a bounded linear map. -/
def compactIntegral (j : ℕ) : C(K.sets j, ℂ) →L[ℂ] ℂ := by
  let μ := (volume.restrict (K.sets j)).comap (Subtype.val : K.sets j → ℝ)
  let : IsFiniteMeasure (volume.restrict (K.sets j)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (K.compact j).measure_lt_top⟩
  let L : C(K.sets j, ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' c f := integral_smul c f }
  exact L.mkContinuous (μ.real univ) (fun f ↦ by
    change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
    simpa only [mul_comm] using
      norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall f.norm_coe_le_norm))

theorem compactIntegral_apply (j : ℕ) (f : ℝ → ℂ) (hf : ContinuousOn f (K.sets j)) :
    compactIntegral K j ⟨fun x ↦ f x.val, hf.domRestrict⟩ = ∫ x in K.sets j, f x := by
  change (∫ x : K.sets j, f x.val ∂(volume.restrict (K.sets j)).comap Subtype.val) = _
  rw [integral_subtype_comap (K.compact j).measurableSet]
  rw [Measure.restrict_restrict (K.compact j).measurableSet, inter_self]

/-- Complex compact-support stages, compatible with the previously proved real stages. -/
def complexStage (A : Set ℝ) : Submodule ℂ Tests where
  carrier := {φ | ∀ x ∉ A, φ x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]

theorem complexStage_restrictScalars (A : Set ℝ) :
    (complexStage A).restrictScalars ℝ = ANNS.TestFunctions.stage ⊤ A := rfl

/-- Joint continuity of the integral pairing on C∞ times each compact-support stage. -/
theorem integral_pairing_continuous_stage (j : ℕ) :
    Continuous (fun p : ANNS.SmoothFunctions.Space isOpen_univ K × complexStage (K.sets j) ↦
      ∫ x, p.1.val x * p.2.val x) := by
  have h : Continuous (fun p : ANNS.SmoothFunctions.Space isOpen_univ K × complexStage (K.sets j) ↦
      compactIntegral K j (smoothRestriction K j p.1 * testRestriction K j p.2.val)) :=
    (compactIntegral K j).continuous.comp
    (((smoothRestriction K j).continuous.comp continuous_fst).mul
      ((testRestriction K j).continuous.comp (continuous_subtypeVal.comp continuous_snd)))
  apply h.congr
  intro p
  have hc : ContinuousOn (fun x ↦ p.1.val x * p.2.val x) (K.sets j) :=
    ((ANNS.SmoothFunctions.contDiff_real K p.1).continuous.mul p.2.val.continuous).continuousOn
  change compactIntegral K j ⟨fun x : K.sets j ↦ p.1.val x.val * p.2.val x.val, hc.domRestrict⟩ = _
  apply (compactIntegral_apply K j (fun x ↦ p.1.val x * p.2.val x) hc).trans
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [p.2.property x hx, mul_zero]

end ANNS.Distribution.RealLine
