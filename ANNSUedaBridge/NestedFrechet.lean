module

public import ANNSUedaBridge.NestedSteinRows

/-! # ANNS IV.1.44. Completeness for the actual Čech complexes of nested opens. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII.FiberExpansion
open UnionOne
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]
open Topology

namespace Nest
variable (U₀ : ℕ → I → Opens X) (hU : Antitone U₀) {i j k : ℕ}

open scoped Sequence

variable [Countable I]

theorem vertices_frechet : (vertices M U₀ hU).FrechetStages :=
  ⟨fun n => inferInstanceAs (T2Space (Cech.Cochains (X:=X) M (U₀ n) 0)),
   fun n => inferInstanceAs (FirstCountableTopology (Cech.Cochains (X:=X) M (U₀ n) 0)),
   fun n => Sequence.complete_natural (F:=Cech.Cochains (X:=X) M (U₀ n) 0)⟩

theorem cocycles_frechet : (cocycles M U₀ hU).FrechetStages := by
  refine ⟨fun n => inferInstanceAs (T2Space (cycles (X:=X) M (U₀ n))),
    fun n => IsInducing.firstCountableTopology
      (f:=(Cech.outgoing (X:=X) M (U₀ n) 1).ker.subtype) .subtypeVal,?_⟩
  intro n
  let _ : CompleteSpace (cycles (X:=X) M (U₀ n)) :=
    (Cech.outgoing (X:=X) M (U₀ n) 1).isClosed_ker.completeSpace_coe
  let _ : IsUniformAddGroup (cycles (X:=X) M (U₀ n)) :=
    (Cech.outgoing (X:=X) M (U₀ n) 1).ker.toAddSubgroup.isUniformAddGroup
  exact Sequence.complete_natural (F:=↥(cycles (X:=X) M (U₀ n)))

end Nest
end LinearTube
end
end ANNS.ChapterIV.JetTopology
