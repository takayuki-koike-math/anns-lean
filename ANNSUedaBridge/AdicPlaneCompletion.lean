module

public import ANNSUedaBridge.AdicPlaneEntry

/-! # ANNS IV.2.20. Separation and failure of completeness of the formal stalk in its geometric ideal -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

open CommonDomain

open TopCat

theorem completed_value (a : Stalk 0) :
    completeStalk (Tower.of extendedIdeal a) = canonical 0 a := by
  apply (analytic_dense.limitEquiv).injective
  rw [completeStalk,RingEquiv.apply_symm_apply]
  exact FormalPrinciple.Change.Tower.ext fun n => (finite_agrees n a).symm

theorem separated_stalk : Injective (Tower.of extendedIdeal) := by
  intro a b e
  apply canonical_injective
  rw [← completed_value,← completed_value,e]

theorem not_precomplete : ¬ IsPrecomplete extendedIdeal (Stalk 0) := by
  intro h
  obtain ⟨a,e⟩ := complete extendedIdeal (completeStalk.symm missing)
  apply not_represented
  exact ⟨a,by rw [← completed_value,e,RingEquiv.apply_symm_apply]⟩

/-- One explicit compatible family is representable at every finite order,
but is not simultaneously realized by any germ of the completed sheaf. -/
theorem strict_comparison :
    (∀ n, ∃ a : LocalRing R (point 0),
      level localIdeal n (canonical 0 (analytic a)) = level localIdeal n missing) ∧
    missing ∉ (canonical 0).range := by
  refine ⟨fun n => ?_,not_represented⟩
  obtain ⟨a,h⟩ := Ideal.Quotient.mk_surjective (level localIdeal n missing)
  exact ⟨a,by rw [canonical_analytic];exact h⟩

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
