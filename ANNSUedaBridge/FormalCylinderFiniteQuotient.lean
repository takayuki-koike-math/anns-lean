module

public import ANNSUedaBridge.FormalCylinderFiniteGlue
public import ANNSUedaBridge.FormalCylinderUnits

/-! # ANNS IV.2.10. Sections of the analytic thickening are the actual truncated power series -/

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
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

open ANNS.FormalPowerSeries
variable {m n : ℕ}

theorem projection_eq_iff {s t : Series V r} :
    projectionJet V r n s = projectionJet V r n t ↔
      Tower.take (variableIdeal V r) n s = Tower.take (variableIdeal V r) n t := by
  rw [variableIdeal,jet_eq_iff]
  constructor
  · intro h a ha
    refine readSection_ext fun z => ?_
    have e := congrArg (atJet z r n) h
    rw [at_projection,at_projection] at e
    exact same_coeff ha e
  · intro h
    apply finite_ext
    intro z
    rw [at_projection,at_projection,trunc_eq_iff]
    exact fun a ha => congrArg (readSection V z) (h a ha)

theorem projection_kernel (V : Opens U) (r n : ℕ) :
    RingHom.ker (projectionJet V r n) = variableIdeal V r ^ (n+1) := by
  ext s
  rw [RingHom.mem_ker,← map_zero (projectionJet V r n),projection_eq_iff,map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

def finite (V : Opens U) (r n : ℕ) :
    Jet (variableIdeal V r) n ≃+* FiniteSec V r n :=
  (Ideal.quotEquivOfEq (projection_kernel V r n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (projection_onto V r n))

theorem finite_take (s : Series V r) (n : ℕ) :
    finite V r n (Tower.take _ n s) = projectionJet V r n s := rfl

theorem finite_compatible (s : Jet (variableIdeal V r) n) (e : m ≤ n) :
    JetStage.recut (equations U r) e (sliceOpen V r) (finite V r n s) =
      finite V r m (lower _ e s) := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact JetStage.recut_truncate e (sections V r t)

theorem projection_truncation (s : Series V r) (n : ℕ) :
    projectionJet V r n (s.truncTotal (n+1)).toMvPowerSeries = projectionJet V r n s :=
  projection_eq_iff.mpr (jet_truncated s n)

theorem projection_natural (s : Series V r) (i : W ⟶ V) (n : ℕ) :
    JetStage.restrict (equations U r) n (sliceMap r i) (projectionJet V r n s) =
      projectionJet W r n (restrictSeries r i s) :=
  congrArg (JetStage.truncate (equations U r) n (sliceOpen W r)) (sections_natural s i)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
