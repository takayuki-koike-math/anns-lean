module

public import ANNSUedaBridge.FormalIVQuotientPull
public import ANNSUedaBridge.FormalIVChangeRows
public import ANNSUedaBridge.FormalTensorIntersections
public import ANNSUedaBridge.FormalTensorAnalytic

/-! # ANNS IV.2.16. Transport of a presentation matrix by a closed immersion -/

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
variable (D : DefiningIdeal R)

abbrev pullRow (s : I → Coherence.Sec M U) (i : I) :
    Coherence.Sec (restrictModule D M) (D.pre U) := pulled D (s i)

abbrev pullCols (r : J → I → Division.Fun R U) (j : J) (i : I) :
    Division.Fun D.object (D.pre U) := D.restriction U (r j i)

omit [Fintype I] in
theorem pull_vals (p : D.base) (u : p.val ∈ U) (s : I → Coherence.Sec M U) :
    vals (R := D.object) (x := p) (B := D.pre U) u (pullRow D s) =
      pointUnit D M p ∘ vals (x := p.val) u s :=
  funext fun i => (pointUnit_germ D M p u (s i)).symm

omit [Fintype I] [Fintype J] in
theorem pull_cols (p : D.base) (u : p.val ∈ U) (r : J → I → Division.Fun R U) :
    cols (R := D.object) (x := p) (B := D.pre U) u (pullCols D r) =
      fun j => scalarAt D p ∘ cols (R := R) (x := p.val) u r j :=
  funext fun j => funext fun i => (D.germRestrict_apply p u (r j i)).symm

theorem pull_spans {s : I → Coherence.Sec M U} (g : Spans M s) :
    Spans (restrictModule D M) (U := D.pre U) (pullRow D s) := by
  apply (spans (R := D.object) (M := restrictModule D M) (B := D.pre U) (pullRow D s)).mpr
  intro p u z
  let := pointModule D.object (restrictModule D M) p
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  change z ∈ Submodule.span (LocalRing D.object p)
    (Set.range (vals (R := D.object) (B := D.pre U) (x := p) u (pullRow D s)))
  rw [pull_vals,Scalar.row_onto (scalarAt D p) _ (pointUnit_smul D M p)
    (pointUnit_onto D M p) (span_vals g (x := p.val) u)]
  exact Submodule.mem_top

theorem pull_presents {s : I → Coherence.Sec M U} {r : J → I → Division.Fun R U}
    (g : Spans M s) (a : Presents s r) :
    Presents (R := D.object) (M := restrictModule D M) (B := D.pre U)
      (pullRow D s) (pullCols D r) := by
  intro p u
  let := pointModule D.object (restrictModule D M) p
  rw [equation,pull_vals,pull_cols]
  have e (z : At M p.val) : pointUnit D M p z = 0 ↔
      z ∈ RingHom.ker (scalarAt D p) • (⊤ : Submodule (LocalRing R p.val) (At M p.val)) := by
    have eq : RingHom.ker (scalarAt D p) = D.atPoint p.val := D.germRestrict_ker p
    rw [eq]
    exact pointUnit_zero D M p z
  exact Scalar.row_relations (scalarAt D p) _ (pointUnit_smul D M p)
    (D.germRestrict_surjective p) e (span_vals g (x := p.val) u) (a p.val u)

end FormalModules

end ANNS.ChapterIV.SteinLimit
