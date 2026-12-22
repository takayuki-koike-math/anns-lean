module

public import ANNSUedaBridge.AdicPlaneAssemble

/-! # ANNS IV.2.20. The ring of sections on each open set and compatibility with restriction -/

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

open PowerSeries

theorem extract_realize (t : Series A) : extract (realize A t) = t := by
  apply PowerSeries.ext
  intro n
  rw [extract_coeff]
  apply Subtype.ext
  funext z
  change Oka.HolGerm.value (coeff n (expand z (atJet (realize A t) z))) = _
  rw [realize_jet,expand_pointJet]
  change Oka.HolGerm.value (coeff n (PowerSeries.map (atBase z) t)) = _
  rw [PowerSeries.coeff_map,base_apply]

def modelEquiv (A : Opens ℂ) : Series A ≃+* Sec A where
  __ := realize A
  invFun := extract
  left_inv := extract_realize
  right_inv := realize_extract

theorem symm_extract (s : Sec A) : (modelEquiv A).symm s = extract s := rfl

abbrev res (e : B ≤ A) : Sec A →+* Sec B := Model.restrict J (homOfLE (traceOpen_mono e))

theorem restrict_extract (e : B ≤ A) (s : Sec A) :
    extract (res e s) = PowerSeries.map (CommonDomain.restrict e) (extract s) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map,extract_coeff,extract_coeff]
  rfl

theorem natural (e : B ≤ A) (t : Series A) :
    res e (modelEquiv A t) = modelEquiv B (PowerSeries.map (CommonDomain.restrict e) t) := by
  apply (modelEquiv B).symm.injective
  rw [RingEquiv.symm_apply_apply,symm_extract,restrict_extract,← symm_extract,
    RingEquiv.symm_apply_apply]

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
