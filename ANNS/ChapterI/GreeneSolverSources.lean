module

public import ANNS.ChapterI.GreeneWeakEvaluation

/-! # The Fréchet space of smooth sources and its map into L²
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

variable (D : Compacts (Chart n))

theorem stage_baire : BaireSpace (SmoothSupported.Space D) := by
  let : CompleteSpace (SmoothSupported.Space D) := SmoothSupported.completeSpace D
  let : FirstCountableTopology (SmoothSupported.Space D) := (SmoothSupported.frechet _).2.2.2
  let : (uniformity (SmoothSupported.Space D)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  infer_instance

def realSource : SmoothSupported.Space D →ₗ[ℝ] Hilbert n where
  toFun b := ltwo volume (fun y ↦ (b y).re)
  map_add' b c := by
    simp only [FunLike.coe_add,Pi.add_apply,Complex.add_re]
    exact (ltwo volume).map_add _ _
  map_smul' c b := by
    simp only [FunLike.coe_smul,Pi.smul_apply,Complex.smul_re,RingHom.id_apply]
    exact (ltwo volume).map_smul _ _

theorem source_mem (b : SmoothSupported.Space D) :
    MemLp (fun y ↦ (b y).re) 2 volume :=
  (Complex.continuous_re.comp b.continuous).memLp_of_hasCompactSupport
    (b.hasCompactSupport.comp_left (g := Complex.re) rfl)

theorem source_continuous : Continuous (realSource D) := by
  let p := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
    (F := ℂ) (n := ⊤) (K := D)
  let b := (D : Set (Chart n)).indicator (fun _ ↦ (1:ℝ))
  have hb : MemLp b 2 volume := memLp_indicator_const 2 D.isCompact.measurableSet.nullMeasurableSet
    _ (Or.inr D.isCompact.measure_lt_top.ne)
  apply continuous_of_continuousAt_zero (realSource D)
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun u ↦ ‖p u‖ * ‖ltwo volume b‖) ?_ ?_
  · intro u
    apply ltwo_bound (source_mem D u) hb
    intro y
    by_cases hy : y ∈ (D : Set (Chart n))
    · simpa [b,hy] using (Complex.abs_re_le_norm (u y)).trans ((p u).norm_coe_le_norm y)
    · simp [b,hy,u.zero_on_compl hy]
  · simpa using (p.continuous.tendsto 0).norm.mul_const ‖ltwo volume b‖

def source : SmoothSupported.Space D →L[ℝ] Hilbert n :=
  ⟨realSource D,source_continuous D⟩

variable {D} (S : P.Solver D)

theorem Solver.weak (h : P.Good U) (_ho : IsOpen U) (hu : U ⊆ D)
    (b : SmoothSupported.Space D) :
    P.WeakPoisson U (charge volume (S.op (source D b))) (fun y ↦ (b y).re / P.ρ y) := by
  intro f hf hc hs
  let v : Tests D := ⟨f,hf,fun _ he ↦
    image_eq_zero_of_notMem_tsupport (fun hz ↦ he (hu (hs hz)))⟩
  change charge volume _ (P.weighted v) = _
  rw [charge_eq,S.test]
  change inner ℝ (ltwo volume (fun y ↦ (b y).re)) (ltwo volume f) = _
  rw [inner_ltwo (source_mem D b) (hf.continuous.memLp_of_hasCompactSupport hc)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · rw [mul_div_cancel₀ _ (h.positive y hy).ne']
  · simp [image_eq_zero_of_notMem_tsupport (fun ht ↦ hy (hs ht))]

theorem Solver.smooth (h : P.Good U) (ho : IsOpen U) (hu : U ⊆ D)
    (b : SmoothSupported.Space D) :
    ∃ u : Chart n → ℝ,ContDiffOn ℝ ∞ u U ∧
      EqOn (P.weighted u) (fun y ↦ (b y).re) U ∧
      ∀ f : Chart n → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        charge volume (S.op (source D b)) f = ∫ y,u y * f y := by
  obtain ⟨u,h1,h2,h3⟩ := (S.weak h ho hu b).regularity h ho
    ((Complex.reCLM.contDiff.comp b.contDiff).contDiffOn.div h.density
      (fun _ hy ↦ (h.positive _ hy).ne')) (lp_order_zero _ _)
  refine ⟨u,h1,fun y hy ↦ ?_,h3⟩
  rw [Divergence.weighted,h2 hy]
  exact mul_div_cancel₀ _ (h.positive y hy).ne'

end Divergence

end ANNS.GreeneWu
