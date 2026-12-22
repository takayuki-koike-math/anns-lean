module

public import ANNSUedaBridge.AdicPlaneCounterexample
public import ANNSUedaBridge.AdicGermEntry

/-! # ANNS IV.2.20. The analytic map on stalks and all quotients by powers of the extended ideal -/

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

abbrev localIdeal := J.atPoint (point 0)
abbrev analytic : LocalRing R (point 0) →+* Stalk 0 := Model.entry J (axis 0)
abbrev extendedIdeal := localIdeal.map analytic

theorem canonical_analytic (x : LocalRing R (point 0)) :
    canonical 0 (analytic x) = Tower.of localIdeal x :=
  Model.value_entry J (axis 0) x

theorem via_germs (x : LocalRing R (point 0)) :
    germs 0 (analyticMap (chart (point 0) x)) = analytic x := by
  apply canonical_injective
  apply (expand 0).injective
  rw [compare_value,commutes,canonical_analytic,expand_of]

theorem factor :
    analytic = (germs 0).toRingHom.comp (analyticMap.comp (chart (point 0)).toRingHom) :=
  RingHom.ext fun x => (via_germs x).symm

theorem analytic_mono : Injective analytic :=
  fun x y e => (chart _).injective (analytic_injective ((germs 0).injective
    ((via_germs x).trans (e.trans (via_germs y).symm))))

theorem analytic_ideal : extendedIdeal = D.map (germs 0).toRingHom := by
  rw [extendedIdeal,factor,← Ideal.map_map,← Ideal.map_map,localIdeal,axis_ideal,extended]

theorem analytic_dense : DenseMap localIdeal extendedIdeal analytic := by
  rw [factor]
  exact (DenseMap.of_equiv (germs 0) analytic_ideal.symm).comp
    (dense.comp (DenseMap.of_equiv _ (axis_ideal 0)))

def entryFinite (n : ℕ) : Jet localIdeal n ≃+* Jet extendedIdeal n :=
  analytic_dense.jetEquiv n


def completeStalk : Limit extendedIdeal ≃+* Jets 0 :=
  analytic_dense.limitEquiv.symm

theorem orders (n : ℕ) (a : Stalk 0) :
    a ∈ extendedIdeal ^ n ↔ expand 0 (canonical 0 a) ∈ CommonDomain.transverse 0 ^ n := by
  have g := (DenseMap.of_equiv (germs 0) analytic_ideal.symm).orders n ((germs 0).symm a)
  change (germs 0).symm a ∈ D ^ n ↔ germs 0 ((germs 0).symm a) ∈ extendedIdeal ^ n at g
  rw [RingEquiv.apply_symm_apply] at g
  rw [← g, D,CommonDomain.orders,inverse_square]

attribute [local instance] CommonDomain.transverse_complete

theorem finite_agrees (n : ℕ) (a : Stalk 0) :
    entryFinite n (level localIdeal n (canonical 0 a)) = Tower.take extendedIdeal n a := by
  obtain ⟨s,h⟩ := Ideal.Quotient.mk_surjective (level localIdeal n (canonical 0 a))
  rw [← h]
  change Tower.take extendedIdeal n (analytic s) = _
  apply Ideal.Quotient.eq.mpr
  rw [orders,map_sub,canonical_analytic,map_sub]
  apply Ideal.Quotient.eq.mp
  have q := congrArg ((comparison 0).jetEquiv n) h
  exact ((comparison 0).finite (Tower.of localIdeal s) n).trans
    (q.trans ((comparison 0).finite (canonical 0 a) n).symm)

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
