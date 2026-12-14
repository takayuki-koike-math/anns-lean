module

public import ANNS.ChapterI.OrdinaryDifferentialEquations

/-! # ANNS I.4.13–I.4.14: the complete curve space and Picard contraction

Unlike mathlib's internal ODE function space, this space imposes the ball
condition at every time, exactly as in ANNS. Its metric is the uniform metric.
-/

@[expose] public section

open Set Metric Function MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace ANNS.ODE

variable {E : Type*} [NormedAddCommGroup E]

/-- All M-Lipschitz curves on the closed interval with values in the prescribed ball. -/
abbrev CurveSpace (α δ : ℝ) (β : E) (b : ℝ) (M : ℝ≥0) : Type _ :=
  {g : C(Icc (α - δ) (α + δ), E) // LipschitzWith M g ∧ ∀ t, g t ∈ closedBall β b}

namespace CurveSpace

variable {α δ : ℝ} {β : E} {b : ℝ} {M : ℝ≥0}

instance : CoeFun (CurveSpace α δ β b M) (fun _ => Icc (α - δ) (α + δ) → E) :=
  ⟨fun g => g.val⟩

theorem isClosed : IsClosed {g : C(Icc (α - δ) (α + δ), E) |
    LipschitzWith M g ∧ ∀ t, g t ∈ closedBall β b} := by
  rw [ofPred_and]
  apply (isClosed_setOfPred_lipschitzWith M |>.preimage continuous_coeFun).inter
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_closedBall.preimage (by fun_prop)

instance [CompleteSpace E] : CompleteSpace (CurveSpace α δ β b M) :=
  isClosed.completeSpace_coe

/-- The source's uniform distance is the inherited metric. -/
theorem dist_eq_iSup (g h : CurveSpace α δ β b M) :
    dist g h = ⨆ t, ‖g t - h t‖ := by
  change dist g.val h.val = _
  rw [ContinuousMap.dist_eq_iSup]
  simp only [dist_eq_norm]

noncomputable def const (hb : 0 ≤ b) : CurveSpace α δ β b M :=
  ⟨ContinuousMap.const _ β, (LipschitzWith.const β).weaken zero_le,
    fun _ => mem_closedBall_self hb⟩

noncomputable def extend (hδ : 0 ≤ δ) (g : CurveSpace α δ β b M) (t : ℝ) : E :=
  g (projIcc (α - δ) (α + δ) (by linarith) t)

theorem extend_mem (hδ : 0 ≤ δ) (g : CurveSpace α δ β b M) (t : ℝ) :
    g.extend hδ t ∈ closedBall β b := g.property.2 _

theorem continuous_extend (hδ : 0 ≤ δ) (g : CurveSpace α δ β b M) :
    Continuous (g.extend hδ) := g.val.continuous.comp continuous_projIcc

theorem extend_of_mem (hδ : 0 ≤ δ) (g : CurveSpace α δ β b M) {t : ℝ}
    (ht : t ∈ Icc (α - δ) (α + δ)) : g.extend hδ t = g ⟨t, ht⟩ := by
  dsimp only [extend]
  congr 1
  exact projIcc_of_mem _ ht

end CurveSpace

namespace Data

variable [NormedSpace ℝ E] {f : ℝ → E → E} {α : ℝ} {β : E} {a b L M : ℝ}
  (d : Data f α β a b L M)

omit [NormedSpace ℝ E] in
theorem continuousOn_integrand (g : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩) :
    ContinuousOn (fun t => f t (g.extend d.radius_pos.le t))
      (Icc (α - timeRadius a b L M) (α + timeRadius a b L M)) :=
  d.continuous.comp (continuousOn_id.prodMk (g.continuous_extend d.radius_pos.le).continuousOn)
    (fun t ht => ⟨time_mem ht, g.extend_mem d.radius_pos.le t⟩)

omit [NormedSpace ℝ E] in
theorem integrable_integrand (g : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩)
    (t : Icc (α - timeRadius a b L M) (α + timeRadius a b L M)) :
    IntervalIntegrable (fun s => f s (g.extend d.radius_pos.le s)) volume α t :=
  ((d.continuousOn_integrand g).mono (uIcc_subset_Icc d.initialTime.property t.property)).intervalIntegrable

theorem picard_lipschitz (g : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩) :
    LipschitzWith ⟨M, d.bound_pos.le⟩ (fun t : Icc (α - timeRadius a b L M) (α + timeRadius a b L M) =>
      _root_.ODE.picard f α β (g.extend d.radius_pos.le) t) := by
  apply LipschitzWith.of_dist_le_mul
  intro t₁ t₂
  rw [dist_eq_norm, _root_.ODE.picard_apply, _root_.ODE.picard_apply, add_sub_add_left_eq_sub,
    integral_interval_sub_left (d.integrable_integrand g t₁) (d.integrable_integrand g t₂),
    Subtype.dist_eq, Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht := subset_trans uIoc_subset_uIcc (uIcc_subset_Icc t₂.property t₁.property) ht
  exact d.bound t (time_mem ht) _ (g.extend_mem d.radius_pos.le t)

theorem picard_mem (g : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩)
    (t : Icc (α - timeRadius a b L M) (α + timeRadius a b L M)) :
    _root_.ODE.picard f α β (g.extend d.radius_pos.le) t ∈ closedBall β b := by
  rw [mem_closedBall]
  have hh := (d.picard_lipschitz g).dist_le_mul t d.initialTime
  have he : _root_.ODE.picard f α β (g.extend d.radius_pos.le) d.initialTime = β := by
    change _root_.ODE.picard f α β (g.extend d.radius_pos.le) α = β
    simp
  rw [he] at hh
  have ht : |(t : ℝ) - α| ≤ timeRadius a b L M := by
    rw [abs_le]
    constructor <;> linarith [t.property.1, t.property.2]
  calc
    _ ≤ M * |(t : ℝ) - α| := hh
    _ ≤ M * timeRadius a b L M := mul_le_mul_of_nonneg_left ht d.bound_pos.le
    _ ≤ b := timeRadius_mul_bound d.bound_pos

/-- The exact Picard operator of ANNS, with its range and Lipschitz properties built in. -/
noncomputable def picard (g : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩) : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩ :=
  ⟨⟨_, (d.picard_lipschitz g).continuous⟩, d.picard_lipschitz g, d.picard_mem g⟩

theorem picard_apply (g : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩)
    (t : Icc (α - timeRadius a b L M) (α + timeRadius a b L M)) :
    (d.picard g).val t = β + ∫ s in α..(t : ℝ), f s (g.extend d.radius_pos.le s) := rfl

/-- ANNS's one-step contraction estimate, with contraction constant 1/2. -/
theorem picard_dist_le (g h : CurveSpace α (timeRadius a b L M) β b ⟨M, d.bound_pos.le⟩) : dist (d.picard g) (d.picard h) ≤ (1 / 2 : ℝ) * dist g h := by
  change dist (d.picard g).val (d.picard h).val ≤ _
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  rw [dist_eq_norm, d.picard_apply, d.picard_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (d.integrable_integrand g t) (d.integrable_integrand h t)]
  have hi : ‖∫ s in α..(t : ℝ), (f s (g.extend d.radius_pos.le s) - f s (h.extend d.radius_pos.le s))‖ ≤
      (L * dist g h) * |(t : ℝ) - α| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs := subset_trans uIoc_subset_uIcc (uIcc_subset_Icc d.initialTime.property t.property) hs
    calc
      _ ≤ L * ‖g.extend d.radius_pos.le s - h.extend d.radius_pos.le s‖ :=
        d.lipschitz s (time_mem hs) _ (g.extend_mem d.radius_pos.le s) _ (h.extend_mem d.radius_pos.le s)
      _ ≤ L * dist g h := by
        apply mul_le_mul_of_nonneg_left _ d.lipschitz_pos.le
        rw [g.extend_of_mem d.radius_pos.le hs, h.extend_of_mem d.radius_pos.le hs, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (f := g.val) (g := h.val) ⟨s, hs⟩
  have ht : |(t : ℝ) - α| ≤ timeRadius a b L M := by
    rw [abs_le]
    constructor <;> linarith [t.property.1, t.property.2]
  calc
    _ ≤ (L * dist g h) * |(t : ℝ) - α| := hi
    _ ≤ (L * dist g h) * timeRadius a b L M :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg d.lipschitz_pos.le dist_nonneg)
    _ = (L * timeRadius a b L M) * dist g h := by ring
    _ ≤ (1 / 2 : ℝ) * dist g h := mul_le_mul_of_nonneg_right
      (timeRadius_lipschitz_bound d.lipschitz_pos) dist_nonneg

theorem picard_contracting : ContractingWith (1 / 2 : ℝ≥0) d.picard :=
  ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g h => by simpa using d.picard_dist_le g h⟩

end Data

end ANNS.ODE

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.13: the source's curve space is complete in the sup metric. -/
theorem miniExercise_4_13 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (α δ : ℝ) (β : E) (b : ℝ) (M : ℝ≥0) : CompleteSpace (ODE.CurveSpace α δ β b M) := inferInstance

/-- ANNS Mini-Exercise I.4.14: the well-defined Picard map is a contraction with constant 1/2. -/
theorem miniExercise_4_14 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {α : ℝ} {β : E} {a b L M : ℝ} (d : ODE.Data f α β a b L M) :
    ContractingWith (1 / 2 : ℝ≥0) d.picard := d.picard_contracting

end ANNS.ChapterI
