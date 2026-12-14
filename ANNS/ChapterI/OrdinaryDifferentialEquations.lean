module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Tactic

/-! # ANNS I.4.12–I.4.14: Picard–Lindelöf

The Banach-space formulation specializes to finite products of R, whose
mathlib norm is the maximum norm used in ANNS. We retain the prescribed
time radius, the closed-ball range condition, and uniqueness on the full
open interval. The underlying fixed-point construction is mathlib's.
-/

@[expose] public section

open Set Metric Function MeasureTheory
open scoped Topology NNReal

namespace ANNS.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A range-preserving version of mathlib's Picard–Lindelöf existence interface. -/
theorem exists_solution_in_closedBall [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ}
    {t₀ : Icc tmin tmax} {x₀ x : E} {a r M L : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r M L) (hx : x ∈ closedBall x₀ r) :
    ∃ y : ℝ → E, Continuous y ∧ y t₀ = x ∧
      (∀ t : ℝ, y t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt y (f t (y t)) (Icc tmin tmax) t := by
  obtain ⟨γ, hγ⟩ := _root_.ODE.FunSpace.exists_isFixedPt_next hf hx
  have he (t : ℝ) (ht : t ∈ Icc tmin tmax) :
      γ.compProj t = _root_.ODE.picard f t₀ x γ.compProj t := by
    rw [γ.compProj_of_mem ht]
    exact (_root_.ODE.FunSpace.isFixedPt_next_iff hf hx).mp hγ ⟨t, ht⟩
  have hrange (t : ℝ) : γ.compProj t ∈ closedBall x₀ a := γ.compProj_mem_closedBall hf.mul_max_le
  refine ⟨γ.compProj, γ.continuous_compProj, ?_, hrange, ?_⟩
  · simpa using he t₀ t₀.property
  · intro t ht
    exact (_root_.ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
      γ.continuous_compProj.continuousOn (fun s _ => hrange s) x ht).congr_of_mem he ht

/-- The exact time radius in Theorem I.4.12. -/
noncomputable def timeRadius (a b L M : ℝ) : ℝ := min a (min (b / M) (1 / (2 * L)))

theorem timeRadius_pos {a b L M : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hM : 0 < M) :
    0 < timeRadius a b L M := lt_min ha (lt_min (div_pos hb hM) (by positivity))

theorem timeRadius_le_time (a b L M : ℝ) : timeRadius a b L M ≤ a := min_le_left _ _

theorem timeRadius_mul_bound {a b L M : ℝ} (hM : 0 < M) : M * timeRadius a b L M ≤ b := by
  have hh : timeRadius a b L M ≤ b / M := (min_le_right _ _).trans (min_le_left _ _)
  nlinarith [(le_div_iff₀ hM).mp hh]

theorem timeRadius_lipschitz_bound {a b L M : ℝ} (hL : 0 < L) :
    L * timeRadius a b L M ≤ 1 / 2 := by
  have hh : timeRadius a b L M ≤ 1 / (2 * L) := (min_le_right _ _).trans (min_le_right _ _)
  have := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp hh
  nlinarith

/-- The hypotheses in Theorem I.4.12, with the norm-Lipschitz inequality stated explicitly. -/
structure Data (f : ℝ → E → E) (α : ℝ) (β : E) (a b L M : ℝ) : Prop where
  time_pos : 0 < a
  space_pos : 0 < b
  lipschitz_pos : 0 < L
  bound_pos : 0 < M
  continuous : ContinuousOn (uncurry f) (closedBall α a ×ˢ closedBall β b)
  lipschitz : ∀ t ∈ closedBall α a, ∀ y ∈ closedBall β b, ∀ z ∈ closedBall β b,
    ‖f t y - f t z‖ ≤ L * ‖y - z‖
  bound : ∀ t ∈ closedBall α a, ∀ y ∈ closedBall β b, ‖f t y‖ ≤ M

namespace Data

variable {f : ℝ → E → E} {α : ℝ} {β : E} {a b L M : ℝ} (d : Data f α β a b L M)

include d

omit [NormedSpace ℝ E] in
theorem radius_pos : 0 < timeRadius a b L M :=
  timeRadius_pos d.time_pos d.space_pos d.lipschitz_pos d.bound_pos

omit d in
theorem time_mem {t : ℝ} (ht : t ∈ Icc (α - timeRadius a b L M) (α + timeRadius a b L M)) :
    t ∈ closedBall α a := by
  rw [mem_closedBall, Real.dist_eq, abs_le]
  have hh := timeRadius_le_time a b L M
  constructor <;> linarith [ht.1, ht.2]

omit [NormedSpace ℝ E] in
theorem lipschitzOn {t : ℝ} (ht : t ∈ closedBall α a) :
    LipschitzOnWith ⟨L, d.lipschitz_pos.le⟩ (f t) (closedBall β b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  simp only [dist_eq_norm]
  exact d.lipschitz t ht y hy z hz

def initialTime : Icc (α - timeRadius a b L M) (α + timeRadius a b L M) :=
  ⟨α, by constructor <;> linarith [d.radius_pos]⟩

omit [NormedSpace ℝ E] in
theorem isPicardLindelof : IsPicardLindelof f d.initialTime β
    ⟨b, d.space_pos.le⟩ 0 ⟨M, d.bound_pos.le⟩ ⟨L, d.lipschitz_pos.le⟩ where
  lipschitzOnWith _ ht := d.lipschitzOn (time_mem ht)
  continuousOn y hy := d.continuous.comp (continuousOn_id.prodMk continuousOn_const)
    (fun t ht => ⟨time_mem ht, hy⟩)
  norm_le t ht y hy := d.bound t (time_mem ht) y hy
  mul_max_le := by
    change M * max (α + timeRadius a b L M - α) (α - (α - timeRadius a b L M)) ≤ b - 0
    have h1 : α + timeRadius a b L M - α = timeRadius a b L M := by ring
    have h2 : α - (α - timeRadius a b L M) = timeRadius a b L M := by ring
    rw [h1, h2, max_self, sub_zero]
    exact timeRadius_mul_bound d.bound_pos

end Data

end ANNS.ODE

namespace ANNS.ChapterI

/-- ANNS Theorem I.4.12, including the prescribed interval, range bound, and uniqueness.
Functions on the open interval are represented by arbitrary extensions to R;
uniqueness is consequently `EqOn` on that interval. -/
theorem theorem_4_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {α : ℝ} {β : E} {a b L M : ℝ} (d : ODE.Data f α β a b L M) :
    let δ := ODE.timeRadius a b L M
    ∃ y : ℝ → E, y α = β ∧
      (∀ t ∈ Ioo (α - δ) (α + δ), (t, y t) ∈ closedBall α a ×ˢ closedBall β b ∧
        HasDerivAt y (f t (y t)) t) ∧
      ∀ z : ℝ → E, z α = β →
        (∀ t ∈ Ioo (α - δ) (α + δ), (t, z t) ∈ closedBall α a ×ˢ closedBall β b ∧
          HasDerivAt z (f t (z t)) t) → EqOn y z (Ioo (α - δ) (α + δ)) := by
  dsimp only
  obtain ⟨y, _, hy0, hyrange, hyderiv⟩ := ODE.exists_solution_in_closedBall d.isPicardLindelof
    (x := β) (mem_closedBall_self (le_refl (0 : ℝ)))
  have hy (t : ℝ) (ht : t ∈ Ioo (α - ODE.timeRadius a b L M) (α + ODE.timeRadius a b L M)) :
      (t, y t) ∈ closedBall α a ×ˢ closedBall β b ∧ HasDerivAt y (f t (y t)) t :=
    ⟨⟨ODE.Data.time_mem (Ioo_subset_Icc_self ht), hyrange t⟩,
      (hyderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  refine ⟨y, hy0, hy, ?_⟩
  intro z hz0 hz
  apply ODE_solution_unique_of_mem_Ioo (s := fun _ => closedBall β b)
    (K := ⟨L, d.lipschitz_pos.le⟩)
    (fun t ht => d.lipschitzOn (ODE.Data.time_mem (Ioo_subset_Icc_self ht)))
    (show α ∈ Ioo (α - ODE.timeRadius a b L M) (α + ODE.timeRadius a b L M) from
      ⟨by linarith [d.radius_pos], by linarith [d.radius_pos]⟩)
    (fun t ht => ⟨(hy t ht).2, (hy t ht).1.2⟩)
    (fun t ht => ⟨(hz t ht).2, (hz t ht).1.2⟩)
  exact hy0.trans hz0.symm

end ANNS.ChapterI
