module

public import ANNSUedaBridge.FormalIVReflectFrame
public import ANNSUedaBridge.FormalIVLiftSequence
public import ANNSUedaBridge.FormalIVWholeStein

/-! # ANNS IV.2.16. Cartan A for arbitrary formal Stein spaces -/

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

theorem compact_cartanA (h : IsFormal R) (s : SteinSpace (stage R 0)) (k : Coherent M) :
    Cartan.CompactGeneration M := by
  intro K a
  obtain ⟨r,t,B,i,g⟩ := cartan_compact (h.finite 0) s (stage_coherent h k 0)
    (Compact.onStage R K 0) (Compact.onStage_compact a 0)
  choose f b using fun j => lift_stage (Compact.whole h s) k 0 (t j)
  let V := Compact.upOpen R 0 B
  refine ⟨r,f,V,fun x d => i (show Compact.place R 0 x ∈ Compact.onStage R K 0 from d),?_⟩
  apply reflect_frame k.1
  have e : pullRow (thick (ideal R) 0) (fun j => Coherence.cut M (show V ≤ ⊤ from le_top) (f j)) =
      fun j => Coherence.cut (onStage M 0) (show B ≤ ⊤ from le_top) (t j) := by
    funext j
    exact (pulled_cut 0 le_top (f j)).trans
      (congrArg (Coherence.cut (onStage M 0) (show B ≤ ⊤ from le_top)) (b j))
  change Spans _ (pullRow (thick (ideal R) 0)
    (fun j => Coherence.cut M (show V ≤ ⊤ from le_top) (f j)))
  rw [e]
  exact g

/-- IV.2.16(ii), the Stein condition on every finite order and generation
of every formal stalk by a finite tuple of global sections. -/
theorem theorem_2_16_ii_A (h : IsFormal R) (s : SteinSpace (stage R 0)) (k : Coherent M) :
    (∀ n, SteinSpace (stage R n)) ∧ Cartan.GlobalGeneration M :=
  ⟨Compact.stein_stage h s,(compact_cartanA h s k).point⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
