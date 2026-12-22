module

public import ANNSUedaBridge.FormalIVOpenLift
public import ANNS.ChapterIII.CartanSpace
public import Oka.CoverOpenStein

/-! # ANNS IV.2.14. Transfer of generators from an open complex subspace -/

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

open Oka.Grauert Oka.Stein
open Oka.Transfer (rst rst_rst)
namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (ComplexGeometry.structureSheaf R)} {I : Type} [Fintype I]

theorem spans_up {B : Opens U} {s : I → Coherence.Sec (Open.restrict U M) B}
    (a : Spans (Open.restrict U M) s) :
    Spans M (fun i => Open.sec U M B (s i)) := by
  apply (spans_iff_local _).mpr
  intro W j t x hx
  have q : x ∈ U := Open.up_le U (j hx)
  let p : U := ⟨x,q⟩
  let b := (Open.sec U M _).symm (rst M (Open.cut U W) t)
  obtain ⟨T,l,i,g,c,e⟩ := (spans_iff_local s).mp a
    (Open.down U W) (Open.lift U j) b p hx
  refine ⟨Open.up U T,(Open.up_mono U l).trans (Open.cut U W),Open.up_mono U i,
    (Open.up_mem U p).mpr g,c,?_⟩
  have r := congrArg (Open.sec U M T) e
  rw [map_sum] at r
  rw [← rst_rst M (Open.up_mono U l) (Open.cut U W)]
  exact r

omit [Fintype I] in
theorem spans_shrink (i : V ≤ U) {s : I → Coherence.Sec M U} (a : Spans M s) :
    Spans M (fun j => rst M i (s j)) := by
  intro y hy
  simpa only [Coherence.germ_res] using a y (i hy)

theorem span_inside {B : Opens U} {s : I → Coherence.Sec (Open.restrict U M) ⊤}
    (a : Spans (Open.restrict U M) (fun j => rst (Open.restrict U M) (le_top (a := B)) (s j))) :
    Spans M (fun j => rst M (Open.up_le U (Y := B))
      (rst M (Open.up_top U) (Open.sec U M ⊤ (s j)))) := by
  simp only [rst_rst]
  exact spans_up a

end Near

end ANNS.ChapterIV.SteinLimit
