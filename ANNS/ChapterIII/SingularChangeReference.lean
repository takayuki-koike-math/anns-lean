module

public import ANNS.ChapterIII.SingularMetric

/-! # ANNS III.2.112. Independence of the smooth background metric and agreement with smooth metrics -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open MeasureTheory Plurisubharmonic
open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} 
namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)


def ofSmooth (g : L.Metric) : L.SingularMetric where
  reference := g
  correction := 0
  integrable a := continuousOn_const.locallyIntegrableOn a.domain.isOpen.measurableSet

theorem smooth_form (g : L.Metric) (x : X) (u v : V x) :
    (ofSmooth g).form x u v = g.form x u v := by simp [pair,ofSmooth]

theorem smooth_weight (g : L.Metric) : (ofSmooth g).weight a = g.weight a := by
  funext x
  simp [weight,ofSmooth]

def rebase (g : L.Metric) : L.SingularMetric where
  reference := g
  correction := h.correction - h.reference.ψ g
  integrable a := (h.integrable a).sub
    ((h.reference.psi_smooth g a).continuousOn.locallyIntegrableOn a.domain.isOpen.measurableSet)

theorem reference_shift (g : L.Metric) :
    ContDiffOn ℝ ∞ (((h.rebase g).correction - h.correction) ∘ a.e.symm) a.domain := by
  convert (h.reference.psi_smooth g a).neg using 1
  funext z
  simp [rebase]

theorem rebase_weight (g : L.Metric) : EqOn ((h.rebase g).weight a) (h.weight a) a.base := by
  intro x hx
  simp only [weight,rebase,Pi.sub_apply,h.reference.psi_apply g a hx]
  ring

theorem rebase_form (g : L.Metric) (x : X) (u v : V x) :
    (h.rebase g).form x u v = h.form x u v := by
  simp only [pair,rebase,Pi.sub_apply]
  rw [h.reference.rescale g x u v,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  rw [neg_sub,sub_eq_add_neg,add_right_comm,add_neg_cancel,zero_add]

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
