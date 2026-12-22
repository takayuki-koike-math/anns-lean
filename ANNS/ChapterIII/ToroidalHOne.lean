module

public import ANNS.ChapterIII.ToroidalClassification
public import ANNS.ChapterIII.KazamaLiouville

/-! # ANNS III.2.202. Comparison with the actual derived H¹ of III.2.198 and examples -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

variable (R : Windows a)

/-- In this family the three criteria in [AK] and the angle estimate
all give the same dichotomy with the quotient topology of III.2.198. -/
theorem theta_H1 (h : Irrational θ) :
    let _ := oneTopology R (phase_norm θ) circular_star
    let L := sheafH R (phase_norm θ) starPlane 1
    (ThetaGroup R θ ↔ FiniteDimensional ℂ L) ∧
    (ThetaGroup R θ ↔ T2Space L) ∧ (WildGroup R θ ↔ ¬ T2Space L) ∧
    (ThetaGroup R θ → Nonempty (L ≃L[ℂ] ℂ) ∧ Module.finrank ℂ L = 1) := by
  let _ := oneTopology R (phase_norm θ) circular_star
  let L := sheafH R (phase_norm θ) starPlane 1
  obtain ⟨a,b⟩ := sheaf_dichotomy R h
  have pos : ThetaGroup R θ ↔ Bound (phase θ) :=
    (remark_2_202 R h).2.1.trans (bound_phase_iff θ).symm
  have neg : WildGroup R θ ↔ ¬ Bound (phase θ) :=
    (remark_2_202 R h).2.2.trans (and_iff_right h)
  have ok : Bound (phase θ) ↔ T2Space L :=
    ⟨fun d => (a d).1.some.toHomeomorph.isEmbedding.t2Space,fun t =>
      Classical.byContradiction fun d => (b d).1 t⟩
  refine ⟨pos.trans ⟨fun d => ?_,fun i => Classical.byContradiction fun d => (b d).2 i⟩,
    pos.trans ok,neg.trans (not_congr ok),fun t => a (pos.mp t)⟩
  obtain ⟨e⟩ := (a d).1
  exact Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective

theorem strict_theta : ∃ θ : ℝ,Irrational θ ∧ ¬ ChapterI.Diophantine θ ∧ ThetaGroup R θ := by
  obtain ⟨θ,h,i,d⟩ := Factorial.strict_implication
  exact ⟨θ,h,i,theta_for_positive R ((bound_phase_iff θ).mp d)⟩

theorem residual_wild : ∀ᶠ θ in residual ℝ, Irrational θ ∧ WildGroup R θ :=
  residual_zero.mono fun _ h => ⟨h.1,wild_for_zero R h⟩

theorem dense_wild : Dense {θ : ℝ | Irrational θ ∧ WildGroup R θ} :=
  dense_of_mem_residual (residual_wild R)

end ANNS.ChapterIII.Kazama.Toroidal
