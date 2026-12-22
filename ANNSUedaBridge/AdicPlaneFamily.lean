module

public import ANNSUedaBridge.AdicPlanePolynomial

/-! # ANNS IV.2.20. The compatible family on the support defined by a power series -/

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

def pointJet (z : A) : Series A →+* Jets z :=
  (expand z).symm.toRingHom.comp (PowerSeries.map (atBase z))

theorem expand_pointJet (z : A) (t : Series A) :
    expand z (pointJet z t) = PowerSeries.map (atBase z) t :=
  (expand z).apply_symm_apply _

theorem jet_level (t : Series A) (z : A) (n : ℕ) :
    level _ n (pointJet z t) =
      Tower.take _ n (germAt R (U:=tube A) (x:=point z) z.property (truncation t n)) := by
  apply (finite_iff z n _ (Tower.of _ (germAt R (U:=tube A) (x:=point z)
    z.property (truncation t n)))).mpr
  intro m h
  rw [expand_pointJet]
  change coeff m (PowerSeries.map (atBase z) t) = _
  rw [PowerSeries.coeff_map]
  exact (truncation_coeff t n z m h).symm

def project (p : traceOpen A) : A := ⟨identify.symm p.val,p.property⟩

theorem inc_project (p : traceOpen A) : inc (project p) = p := Subtype.ext (retract p.val)

def assemble (t : Series A) (p : traceOpen A) : Model.Fiber J p.val :=
  inc_project p ▸ (show Model.Fiber J (inc (project p)).val from pointJet (project p) t)

theorem at_inc (t : Series A) (z : A) : assemble t (inc z) = pointJet z t := rfl

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
