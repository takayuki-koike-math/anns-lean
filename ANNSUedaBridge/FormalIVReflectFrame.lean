module

public import ANNSUedaBridge.FormalIVNakayama
public import ANNSUedaBridge.FormalIVStageComparison
public import ANNSUedaBridge.FormalIVSeparatedLevels

/-! # ANNS IV.2.16. Detecting a frame on the reduction -/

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

open Division

theorem reflect_frame (k : LocallyFinitelyGenerated M)
    {s : I → Coherence.Sec M U}
    (g : Spans (onStage M 0) (pullRow (thick (ideal R) 0) s)) : Spans M s := by
  apply (spans s).mpr
  intro y v z
  let D := thick (ideal R) 0
  let p := Compact.place R 0 y
  let := pointModule D.object (restrictModule D M) p
  have := finite_stalk k p.val
  have t := span_vals (R := D.object) (M := restrictModule D M)
    (x := p) (B := D.pre U) g v
  rw [pull_vals] at t
  have e (a : At M p.val) (b : pointUnit D M p a = 0) :
      a ∈ (ideal R).atPoint p.val • (⊤ : Submodule (LocalRing R p.val) (At M p.val)) := by
    have q := (stage_point_zero (M := M) 0 p a).mp b
    rw [part,Nat.zero_add,pow_one] at q
    exact q
  have q := Scalar.row_lift (scalarAt D p) _ (pointUnit_smul D M p)
    (D.germRestrict_surjective p) _ (adic_radical R p.val) e t
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  exact q.ge Submodule.mem_top

theorem pulled_cut (n : ℕ) (i : V ≤ U) (s : Coherence.Sec M U) :
    pulled (thick (ideal R) n) (Coherence.cut M i s) =
      Coherence.cut (onStage M n)
        (show (thick (ideal R) n).pre V ≤ (thick (ideal R) n).pre U from fun _ a => i a)
        (pulled (thick (ideal R) n) s) :=
  DFunLike.congr_fun (congrArg (fun g => g.hom)
    ((toStage M n).val.naturality (homOfLE i).op)) s

end FormalModules

end ANNS.ChapterIV.SteinLimit
