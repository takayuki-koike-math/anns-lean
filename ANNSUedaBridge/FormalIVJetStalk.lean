module

public import ANNSUedaBridge.FormalSpaceDefinition
public import ANNS.ChapterIII.ClosedStalk

/-! # ANNS IV.2.14. Stalk of a finite analytic thickening -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

open JetStage

def place (R : LocRingSpC) (n : ℕ) (x : R.space) : (thick (ideal R) n).base :=
  ⟨x,(support_stage R n).ge (mem_univ x)⟩

def finiteStalk (R : LocRingSpC) (n : ℕ) (p : (thick (ideal R) n).base) :
    Tower.Jet ((ideal R).atPoint p.val) n ≃+* LocalRing (stage R n) p :=
  (coincide (ideal R) n p).trans ((thick (ideal R) n).stalkQuotient p)

theorem finiteStalk_take (n : ℕ) (p : (thick (ideal R) n).base) (a : LocalRing R p.val) :
    finiteStalk R n p (Tower.take _ n a) = (thick (ideal R) n).germRestrict p a := rfl

theorem finiteStalk_germ (n : ℕ) (p : (thick (ideal R) n).base)
    (hx : p.val ∈ U) (s : Ringed.Sections R.space U) :
    finiteStalk R n p (Tower.take _ n (germAt R hx s)) =
      germAt (stage R n) (U := (thick (ideal R) n).pre U) (x := p)
        hx ((thick (ideal R) n).restriction U s) :=
  (thick (ideal R) n).germRestrict_apply p hx s

theorem jet_noetherian (h : IsFormal R) (n : ℕ) (x : R.space) :
    IsNoetherianRing (Tower.Jet ((ideal R).atPoint x) n) := by
  have := (h.finite n).noetherian (place R n x)
  exact isNoetherianRing_of_ringEquiv _ (finiteStalk R n (place R n x)).symm

end Compact

end ANNS.ChapterIV.SteinLimit
