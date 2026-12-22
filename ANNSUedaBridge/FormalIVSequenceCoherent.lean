module

public import ANNSUedaBridge.FormalIVSequenceKernel
public import ANNSUedaBridge.FormalIVFiniteRelators

/-! # ANNS IV.2.16. Coherence of the limit over the formal structure sheaf -/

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

open Division Sequence
variable {T : StageSystem R}

namespace QuotientSystem
variable {h : IsFormal R} (a : QuotientSystem T) {s : I → Coherence.Sec (limit T) U}

include a

theorem presents_limit (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s)) (b : x ∈ U) :
    ∃ (V : Opens R.space) (d : V ≤ U), x ∈ V ∧
      ∃ (k : ℕ) (r : Fin k → I → Division.Fun R V), Presents (cutRow d s) r := by
  obtain ⟨V,d,v,k,r,c,z⟩ := finite_relators h b s
  refine ⟨V,d,v,k,r,fun y l => le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · rw [equation_cut]
    exact a.kernel_le u e g (d l) (z y l)
  rintro _ ⟨j,rfl⟩
  apply LinearMap.mem_ker.mpr
  exact (atGerm_sum l (cutRow d s) (r j)).symm.trans
    ((congrArg (atGerm (limit T) l) (c j)).trans (map_zero _))

theorem presented_limit (h : IsFormal R) : LocallyPresented (limit T) := by
  intro x
  obtain ⟨V,_,b,u,e,l,s,g⟩ := a.local_frame h (U := ⊤) (x := x) trivial
  obtain ⟨W,d,w,k,r,c⟩ := a.presents_limit u e g b
  exact ⟨W,w,Fin l,Fin k,inferInstance,inferInstance,cutRow d s,r,
    cut_spans d (a.spans_limit e g h),c⟩

theorem coherent_limit (h : IsFormal R) : Coherent (limit T) :=
  (a.presented_limit h).coherent (proposition_2_15 h).1

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
