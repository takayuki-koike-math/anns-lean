module

public import ANNSUedaBridge.FormalIVStagePower

/-! # ANNS IV.2.14. Identifying a jet taken in a higher order neighbourhood -/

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
variable {m n : ℕ}

theorem germ_level (e : m ≤ n) (p : (thick (ideal R) n).base)
    (z : LocalRing R p.val) :
    Tower.take ((ideal (stage R n)).atPoint p) m ((thick (ideal R) n).germRestrict p z) = 0 ↔
      Tower.take ((ideal R).atPoint p.val) m z = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.trans (finite_power_iff e p (Tower.take _ n z))

def nested (e : m ≤ n) (p : (thick (ideal R) n).base) :
    Tower.Jet ((ideal R).atPoint p.val) m →+*
      Tower.Jet ((ideal (stage R n)).atPoint p) m :=
  Ideal.Quotient.lift _ ((Tower.take _ m).comp ((thick (ideal R) n).germRestrict p))
    (fun z hz => (germ_level e p z).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hz))

theorem nested_apply (e : m ≤ n) (p : (thick (ideal R) n).base)
    (z : LocalRing R p.val) :
    nested e p (Tower.take _ m z) =
      Tower.take _ m ((thick (ideal R) n).germRestrict p z) := rfl

theorem nested_lower (e : m ≤ n) (p : (thick (ideal R) n).base)
    (z : Tower.Jet ((ideal R).atPoint p.val) n) :
    nested e p (Tower.lower _ e z) = Tower.take _ m (finiteStalk R n p z) := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem nested_bijective (e : m ≤ n) (p : (thick (ideal R) n).base) :
    Bijective (nested e p) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (germ_level e p a).mp hz
  · intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t,rfl⟩ := (thick (ideal R) n).germRestrict_surjective p a
    exact ⟨Tower.take _ m t,rfl⟩

end Compact

end ANNS.ChapterIV.SteinLimit
