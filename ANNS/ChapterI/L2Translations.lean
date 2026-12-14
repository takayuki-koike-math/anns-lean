module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # Appendix I.8.38: strong continuity of actual L² translations

The translation is the actual measure-preserving pullback on L² classes.
Mathlib's joint continuity theorem applies to Haar measure and, in particular,
to every finite-dimensional compact torus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.L2Translations

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddLeftInvariant]

def shift (t : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x ↦ -t+x) (measurePreserving_add_left μ (-t))

theorem shift_ae (t : G) (u : Lp ℂ 2 μ) : shift μ t u =ᵐ[μ] fun x ↦ u (-t+x) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_left μ (-t))

theorem shift_zero (u : Lp ℂ 2 μ) : shift μ 0 u=u := by
  change Lp.compMeasurePreserving (fun x : G ↦ -0+x) _ u=u
  simp only [neg_zero,zero_add]
  exact Lp.compMeasurePreserving_id_apply u

theorem shift_norm (t : G) (u : Lp ℂ 2 μ) : ‖shift μ t u‖=‖u‖ := (shift μ t).norm_map u

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

theorem shift_continuous (u : Lp ℂ 2 μ) : Continuous (fun t : G ↦ shift μ t u) := by
  let g : C(G,C(G,G)) := (ContinuousMap.mk (fun p : G × G ↦ -p.1+p.2) (by fun_prop)).curry
  exact continuous_const.compMeasurePreservingLp g.continuous
    (fun t ↦ measurePreserving_add_left μ (-t)) (by norm_num)

theorem shift_tendsto_zero (u : Lp ℂ 2 μ) : Tendsto (fun t : G ↦ shift μ t u) (𝓝 0) (𝓝 u) := by
  have h := (shift_continuous μ u).tendsto 0
  rwa [shift_zero] at h

end ANNS.L2Translations
