module

public import ANNS.ChapterIII.LineMetricRatio
public import ANNS.ChapterIII.WeightTransition

/-! # ANNS III.2.112. Singular metrics, their measurable representatives and local weights -/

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

/-- An everywhere finite representative for the real L¹loc correction.
The exceptional set of a psh representative is irrelevant here. -/
structure SingularMetric (L : Presentation A V 1) where
  reference : L.Metric
  correction : X → ℝ
  integrable : ∀ a : L.Display,
    LocallyIntegrableOn (correction ∘ a.e.symm) a.domain volume

namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)

def weight (x : X) : ℝ := h.correction x + h.reference.weight a x

theorem weight_change (ha : x ∈ a.base) (hb : x ∈ b.base) :
    h.weight b x = h.weight a x - Real.log (‖a.coefficient b 0 0 x‖ ^ 2) := by
  rw [weight,weight,h.reference.weight_change a b ha hb,add_sub_assoc]

theorem local_L1 :
    LocallyIntegrableOn (h.weight a ∘ a.e.symm) a.domain volume :=
  (h.integrable a).add ((h.reference.smooth_weight a).continuousOn.locallyIntegrableOn
    a.domain.isOpen.measurableSet)

def form (x : X) : V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ :=
  (Real.exp (-h.correction x) : ℂ) • h.reference.form x

theorem pair (x : X) (u v : V x) :
    h.form x u v = (Real.exp (-h.correction x) : ℂ) * h.reference.form x u v := rfl

theorem symm (x : X) (u v : V x) : h.form x u v = conj (h.form x v u) := by
  rw [pair,pair,map_mul,Complex.conj_ofReal,h.reference.symm]

theorem pos (x : X) (u : V x) (hu : u ≠ 0) : 0 < h.form x u u := by
  rw [pair]
  exact mul_pos (Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩) (h.reference.pos x u hu)

theorem frame_sq (ha : x ∈ a.base) :
    h.form x (a.basisVector x 0) (a.basisVector x 0) = (Real.exp (-h.weight a x) : ℂ) := by
  rw [pair,weight,neg_add,Real.exp_add,Metric.weight,neg_neg,Real.exp_log
    (h.reference.lengthSq_pos a ha),Complex.ofReal_mul,h.reference.lengthSq_coe]

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
