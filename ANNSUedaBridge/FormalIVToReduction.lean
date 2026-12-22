module

public import ANNSUedaBridge.FormalIVReductionPull
public import ANNSUedaBridge.FormalSpaceStalkSquare
public import ANNS.ChapterIII.ReductionMap

/-! # ANNS IV.2.14–16. A reduced source on the same support maps to every finite thickening -/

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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace ValueTransport
open Reduction
variable {R T : LocRingSpC} {U : Opens R.space} {V : Opens T.space}
variable {h : IsComplexSpace R} {k : IsComplexSpace T}

open JetStage
open Intrinsic (ideal stage)
variable (f : T ⟶ R)

/-- Vanishing of the intrinsic ideal follows from preservation of values.
The analytic source here is reduced. The target need not be analytic. -/
theorem kills (k : IsComplexSpace T) (t : Reduced T) (i : IsInducing f.val.base)
    (s : Surjective f.val.base) (n : ℕ) : (thick (ideal R) n).Vanishes f := by
  rw [DefiningIdeal.vanishes_stalk]
  intro p
  change (powerIdeal (ideal R) (n+1)).atPoint _ ≤ _
  rw [power_at]
  refine (Ideal.pow_le_self (by omega : n+1 ≠ 0)).trans ?_
  intro a ha
  have q := (Intrinsic.vanish_homeo f i s p a).mpr ha
  rw [Intrinsic.ideal,← Reduction.nil_eq k,Reduction.mem_nil] at q
  let _ : IsReduced (LocalRing T p) := t p
  exact isNilpotent_iff_eq_zero.mp q

theorem into_stage (k : IsComplexSpace T) (t : Reduced T) (i : IsInducing f.val.base)
    (s : Surjective f.val.base) (n : ℕ) :
    ∃ b : T ⟶ object (stage R n),
      ∀ p, (thick (ideal R) n).j (topology (stage R n) (b.val.base p)) = f.val.base p := by
  let J := thick (ideal R) n
  have v := kills f k t i s n
  let g : T ⟶ stage R n := J.lift f v
  refine ⟨Reduction.descend t g,fun p => ?_⟩
  have e : topology (stage R n) ((Reduction.descend t g).val.base p) = g.val.base p :=
    congrArg (fun u : T ⟶ stage R n => u.val.base p) (Reduction.descend_comp t g)
  exact (congrArg J.j e).trans (J.lift_base f v p)

end ValueTransport

end ANNS.ChapterIV.SteinLimit
