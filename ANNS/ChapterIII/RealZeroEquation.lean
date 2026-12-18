module

public import ANNS.ChapterIII.ComplexModels
public import Mathlib.Analysis.Analytic.Constructions

/-! # ANNS III.2.55. One real-analytic equation for finitely many complex ones -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace RealEquation

variable {E : Type}
    {g : Fin m → E → ℂ} {p : E}

def squares (g : Fin m → E → ℂ) (z : E) : ℝ :=
  ∑ i, Complex.normSq (g i z)

theorem zero_iff : squares g p = 0 ↔ ∀ i, g i p = 0 := by
  rw [squares,Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg _)]
  simp

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem analytic_single {u : E → ℂ} (h : AnalyticAt ℂ u p) :
    AnalyticAt ℝ (fun z ↦ Complex.normSq (u z)) p := by
  have hu : AnalyticAt ℝ u p := h.restrictScalars
  have hr := (Complex.reCLM.analyticAt _).comp hu
  have hi := (Complex.imCLM.analyticAt _).comp hu
  exact (hr.mul hr).add (hi.mul hi)

theorem analytic (h : ∀ i, AnalyticAt ℂ (g i) p) : AnalyticAt ℝ (squares g) p := by
  have ha (t : Finset (Fin m)) :
      AnalyticAt ℝ (fun z ↦ ∑ i ∈ t, Complex.normSq (g i z)) p := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact analyticAt_const
    | @insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      exact (analytic_single (h a)).add ih
  exact ha Finset.univ

end RealEquation

end ANNS.ChapterIII.ComplexGeometry
