module

public import ANNSUedaBridge.FormalIVPullMatrix
public import ANNSUedaBridge.FormalTensorCriterion

/-! # ANNS IV.2.16. Coherence over the actual structure sheaf of the finite thickening -/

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

theorem presentation (hm : Coherent M) : LocallyPresented M := by
  intro y
  obtain ⟨B,b,m,s,g⟩ := hm.1 y
  obtain ⟨A,i,a,K,k,r,w⟩ := relations hm s b
  refine ⟨A,a,Fin m,K,inferInstance,k,cutRow i s,r,cut_spans i g,?_⟩
  intro z v
  rw [equation_cut,w z v]

theorem pull_presentation (D : DefiningIdeal R) (hm : LocallyPresented M) :
    LocallyPresented (restrictModule D M) := by
  intro p
  obtain ⟨U,u,I,K,i,k,s,r,g,a⟩ := hm p.val
  exact ⟨D.pre U,u,I,K,i,k,pullRow D s,pullCols D r,pull_spans D g,pull_presents D g a⟩

theorem pull_coherent (D : DefiningIdeal R) (hm : Coherent M)
    (hr : CoherentRing (ComplexGeometry.structureSheaf D.object)) :
    Coherent (restrictModule D M) :=
  (pull_presentation D (presentation hm)).coherent hr

/-- This is the sheaf-theoretic inverse image with extension of scalars,
as in the adjunction for ringed spaces in Chapter II. -/
abbrev onStage (M : Sh R) (n : ℕ) : Sh (stage R n) :=
  restrictModule (thick (ideal R) n) M

theorem stage_coherent (h : IsFormal R) (k : Coherent M) (n : ℕ) :
    Coherent (onStage M n) :=
  pull_coherent _ k (h.finite n).coherent

theorem stage_point_zero (n : ℕ) (p : (thick (ideal R) n).base) (z : At M p.val) :
    pointUnit (thick (ideal R) n) M p z = 0 ↔ z ∈ part ((ideal R).atPoint p.val) (At M p.val) n := by
  have eq : (thick (ideal R) n).atPoint p.val =
      (ideal R).atPoint p.val ^ (n+1) := power_at (ideal R) (n+1) p.val
  rw [pointUnit_zero,eq]

end FormalModules

end ANNS.ChapterIV.SteinLimit
