module

public import ANNSUedaBridge.AdicPlaneFamily

/-! # ANNS IV.2.20. Holomorphic realization as a section of the sheaf of compatible jets -/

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

theorem representable (t : Series A) (n : ℕ) (p : traceOpen A)
    (h : p.val.val ∈ tube A) :
    level _ n (assemble t p) = Tower.take _ n (germAt R h (truncation t n)) := by
  obtain ⟨z,rfl⟩ : ∃ z, inc z = p := ⟨project p,inc_project p⟩
  exact jet_level t z n

theorem assembled_regular (t : Series A) : Model.Regular J (U:=traceOpen A) (assemble t) := by
  intro p n
  refine ⟨tube A,truncation t n,p.property,Eventually.of_forall ?_⟩
  intro y h b
  exact representable t n ⟨y,h⟩ b

def realize (A : Opens ℂ) : Series A →+* Sec A where
  toFun t := ⟨assemble t,assembled_regular t⟩
  map_zero' := sec_ext fun z => map_zero (pointJet z)
  map_one' := sec_ext fun z => map_one (pointJet z)
  map_add' t u := sec_ext fun z => map_add (pointJet z) t u
  map_mul' t u := sec_ext fun z => map_mul (pointJet z) t u

theorem realize_jet (t : Series A) (z : A) : atJet (realize A t) z = pointJet z t := rfl

theorem realize_extract (s : Sec A) : realize A (extract s) = s := by
  apply sec_ext
  intro z
  apply (expand z).injective
  rw [realize_jet, expand_pointJet]
  exact at_series s z

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
