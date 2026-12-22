module

public import ANNSUedaBridge.FormalIVProductFrame
public import ANNSUedaBridge.FormalIVCoherentIdeal
public import ANNSUedaBridge.FormalTensorRestrict

/-! # ANNS IV.2.16. Local finite generation of the adic submodules -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Constraint Division

theorem product_rows (h : IsFormal R) (hm : LocallyFinitelyGenerated M) (n : ℕ) :
    FiniteRows (Powers.condition (ideal R) M n) := by
  intro x
  obtain ⟨A,a,r,f,t⟩ := (powerIdeal (ideal R) (n+1)).finite_iff.mp
    (Compact.ideal_finite h (n+1)) x
  obtain ⟨B,b,k,s,g⟩ := hm x
  let l : A ⊓ B ≤ A := inf_le_left
  let d : A ⊓ B ≤ B := inf_le_right
  have e (y : R.space) (u : y ∈ A ⊓ B) :
      (ideal R).atPoint y ^ (n+1) = generatedAt (R := R) (cutVec l f) u := by
    rw [← power_at,t y (l u)]
    simp only [generatedAt,cutVec,germAt_res]
  let u := (Fintype.equivFin (Fin r × Fin k)).symm
  let z (j : Fin r × Fin k) := cutVec l f j.1 • cutRow d s j.2
  have q : Generates (Powers.condition (ideal R) M n) z :=
    product_frame (cutVec l f) e _ (cut_spans d g)
  refine ⟨A ⊓ B,⟨a,b⟩,_,z ∘ u,?_⟩
  intro y v
  rw [q y v]
  exact congrArg (Submodule.span (LocalRing R y))
    (u.surjective.range_comp (fun i => atGerm M v (z i))).symm

end FormalModules

end ANNS.ChapterIV.SteinLimit
