module

public import ANNSUedaBridge.AdicPlaneBase

/-! # ANNS IV.2.20. Horizontal lift and the normal coordinate on the cylinder over an open subset -/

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

def tube (A : Opens ℂ) : Opens E :=
  ⟨Prod.fst ⁻¹' (A : Set ℂ),A.isOpen.preimage continuous_fst⟩

def horizontal (s : Hol A) : atlas.Ring (tube A) :=
  Plane.sectionOf (f:=extZero s.val ∘ Prod.fst) (fun p hp =>
    (represented s p.1 hp).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p))

def normal (A : Opens ℂ) : atlas.Ring (tube A) :=
  Plane.sectionOf (f:=Prod.snd) (fun p _ => (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p)

abbrev evalAxis (z : A) : atlas.Ring (tube A) →+* Ambient :=
  read (p:=point z) (U:=tube A) z.property

theorem horizontal_germ (z : A) (s : Hol A) :
    evalAxis z (horizontal s) = lift ℂ (atBase z s) := by
  unfold evalAxis horizontal
  rw [of_regular]
  change _ = lift ℂ (Oka.HolGerm.ofFun (fun t => extZero s.val (t+z.val))
    ((represented s z z.property).comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add _)))
  rw [lift,induced]
  rfl

theorem normal_germ (z : A) : evalAxis z (normal A) = w ℂ := by
  unfold evalAxis normal
  rw [of_regular]
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun q => add_zero q.2))

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
