module

public import ANNSUedaBridge.AdicPlaneTransport
public import ANNSUedaBridge.AdicStalkPoint

/-! # ANNS IV.2.20. Commutativity at the origin with the canonical comparison to the complete local ring -/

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

theorem centered (h : (0:ℂ) ∈ A) (s : Hol A) :
    atBase ⟨0,h⟩ s = toGerm h s :=
  Oka.germAt_zero_center (extZero s.val) (represented s 0 h)

theorem centered_series (h : (0:ℂ) ∈ A) (t : Series A) :
    expand 0 (pointJet ⟨0,h⟩ t) = PowerSeries.map (toGerm h) t := by
  have r := expand_pointJet (A:=A) ⟨0,h⟩ t
  refine r.trans ?_
  apply PowerSeries.ext
  intro n
  exact centered h (PowerSeries.coeff n t)

abbrev Stalk (z : ℂ) := underlying.stalk (axis z)

abbrev canonical (z : ℂ) : Stalk z →+* Jets z := (Model.value J (axis z)).hom

theorem square (a : CommonDomain.formal.stalk (0:ℂ)) :
    expand 0 (canonical 0 ((stalkIso 0).hom a)) = CommonDomain.compare 0 a := by
  obtain ⟨A,h,s,rfl⟩ := CommonDomain.formal.exists_germ_eq a
  rw [transport_germ,compare_germ]
  refine (congrArg (expand 0) (Model.value_germ J (axis 0) (U:=traceOpen A) h (modelEquiv A s))).trans ?_
  exact centered_series h s

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
