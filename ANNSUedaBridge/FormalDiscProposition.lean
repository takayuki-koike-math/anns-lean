module

public import ANNSUedaBridge.FormalDiscQuotients

/-! # ANNS IV.2.10. A point with finitely many formal coordinates, ANNS v1.2 p. 611 -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Point

/-- First part of Example IV.2.10. The explicit formal point has the asserted
global ring, including its scalar map, coordinates and residue map. Its
intrinsic quotients are those of convergent series by truncation. -/
theorem example_2_10_point (r : ℕ) (hr : 0 < r) :
    Intrinsic.IsFormal (space r) ∧
    (∀ y : (space r).space, y = center r) ∧
    (∀ a : ℂ, global r ((space r).scalar a) = MvPowerSeries.C a) ∧
    (∀ i : Fin r, global r (fromAmbient r (variableSection r i)) = MvPowerSeries.X i) ∧
    (∀ s : coefficients r, MvPowerSeries.constantCoeff (global r s) =
      (space r).value (U:=⊤) ⟨center r,trivial⟩ s) ∧
    (vanishing r).map (global r).toRingHom = axes r ∧
    (∀ n : ℕ, ∀ s : coefficients r, level (marked r) n (Point.limit r s) =
      Tower.take (marked r) n ((origin (Fin r)).polynomials
        ((global r s).truncTotal (n+1)))) ∧
    Bijective (Tower.of (vanishing r)) ∧
    vanishing r ≠ nilradical (coefficients r) ∧ nilradical (coefficients r) = ⊥ :=
  ⟨Point.formal r,equal_center r,global_scalar r,global_coordinate r,Point.value r,map_variables r,
    fun n s => (limit_level r n s).trans (quotient_formula r n s),
    Point.complete r,Point.distinct r hr,reduced_ring r⟩

/-- For each order the comparison is an isomorphism induced by truncation.
The map on the inverse limit is fixed at the same time. -/
theorem example_2_10_truncation (r : ℕ) :
    (∀ n, ∃ f : (formalRing r ⧸ axes r ^ (n+1)) ≃+*
        (convergent r ⧸ marked r ^ (n+1)),
      ∀ s : formalRing r, f (Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ ((origin (Fin r)).polynomials (s.truncTotal (n+1)))) ∧
    ∃ f : formalRing r ≃+* Limit (marked r),
      ∀ n s, level (marked r) n (f s) = jets r n (Tower.take _ n s) :=
  ⟨fun n => ⟨jets r n,jets_formula r n⟩,convergentCompletion r,completed_jets r⟩

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
