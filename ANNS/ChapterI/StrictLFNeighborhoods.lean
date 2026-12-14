module

public import ANNS.ChapterI.StrictLFBounded
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.AbsConvex

/-! # Neighborhoods in a locally convex final topology

The absolute-convex neighborhood criterion of Voigt, Theorem 10.5,
is derived from the final-topology property using Minkowski functionals.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped Pointwise

namespace ANNS.StrictLF

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A copy with the topology of one seminorm; no separation is required. -/
def SeminormModel (_p : Seminorm ℝ E) := E

instance (p : Seminorm ℝ E) : AddCommGroup (SeminormModel p) := inferInstanceAs (AddCommGroup E)
instance (p : Seminorm ℝ E) : Module ℝ (SeminormModel p) := inferInstanceAs (Module ℝ E)
instance (p : Seminorm ℝ E) : SeminormedAddCommGroup (SeminormModel p) :=
  p.toAddGroupSeminorm.toSeminormedAddCommGroup
instance (p : Seminorm ℝ E) : NormedSpace ℝ (SeminormModel p) where
  norm_smul_le c x := (map_smul_eq_mul p c x).le

def toSeminormModel (p : Seminorm ℝ E) : E →ₗ[ℝ] SeminormModel p := LinearMap.id

theorem toSeminormModel_norm (p : Seminorm ℝ E) (x : E) : ‖toSeminormModel p x‖ = p x := rfl

variable [tE : TopologicalSpace E] [IsTopologicalAddGroup E]

theorem continuous_toSeminormModel (p : Seminorm ℝ E) (hp : Continuous p) :
    Continuous (toSeminormModel p) := by
  apply continuous_of_continuousAt_zero (toSeminormModel p)
  rw [ContinuousAt, map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [toSeminormModel_norm, map_zero] using hp.tendsto 0

/-- A seminorm is continuous on the limit if it is continuous on every stage. -/
theorem IsFinal.continuous_seminorm {S : ℕ → Submodule ℝ E} (h : IsFinal S)
    (p : Seminorm ℝ E) (hp : ∀ n, Continuous (p ∘ (S n).subtype)) : Continuous p := by
  have hc : Continuous (toSeminormModel p) := by
    apply h.continuous
    intro n
    apply continuous_of_continuousAt_zero ((toSeminormModel p).comp (S n).subtype)
    rw [ContinuousAt, map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, LinearMap.comp_apply, toSeminormModel_norm, map_zero] using (hp n).tendsto 0
  exact hc.norm

variable [ContinuousSMul ℝ E]

/-- An absorbent absolutely convex set is a limit-neighborhood when all stage preimages are neighborhoods. -/
theorem IsFinal.mem_nhds {S : ℕ → Submodule ℝ E} (h : IsFinal S)
    {U : Set E} (hb : Balanced ℝ U) (hc : Convex ℝ U) (ha : Absorbent ℝ U)
    (hU : ∀ n, (S n).subtype ⁻¹' U ∈ 𝓝 0) : U ∈ 𝓝 0 := by
  let p := gaugeSeminorm hb hc ha
  have hp : Continuous p := h.continuous_seminorm p (fun n ↦ by
    change Continuous (p.comp (S n).subtype)
    apply Seminorm.continuous' (r := 1)
    apply mem_of_superset (hU n)
    intro x hx
    rw [Seminorm.mem_closedBall, sub_zero]
    exact gauge_le_one_of_mem hx)
  apply mem_of_superset (Seminorm.ball_mem_nhds hp zero_lt_one)
  intro x hx
  apply setOfPred_gauge_lt_one_subset_self hc ha.zero_mem ha
  exact (Seminorm.mem_ball_zero p).mp hx

omit [IsTopologicalAddGroup E] in
/-- Absorption follows from exhaustion and the stage-neighborhood condition. -/
theorem absorbent_of_stage_nhds (S : ℕ → Submodule ℝ E)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) {U : Set E}
    (hU : ∀ n, (S n).subtype ⁻¹' U ∈ 𝓝 0) : Absorbent ℝ U := by
  rw [absorbent_iff_inv_smul]
  intro x
  obtain ⟨n, hn⟩ := hcover x
  have ha : Absorbent ℝ ((S n).subtype ⁻¹' U) := absorbent_nhds_zero (hU n)
  exact (absorbent_iff_inv_smul.mp ha) (⟨x, hn⟩ : S n)

/-- The absorption hypothesis is automatic for an exhaustive family of stages. -/
theorem IsFinal.absConvex_mem_nhds {S : ℕ → Submodule ℝ E} (h : IsFinal S)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) {U : Set E} (hU : AbsConvex ℝ U)
    (hstage : ∀ n, (S n).subtype ⁻¹' U ∈ 𝓝 0) : U ∈ 𝓝 0 :=
  h.mem_nhds hU.1 hU.2 (absorbent_of_stage_nhds S hcover hstage) hstage

end ANNS.StrictLF
