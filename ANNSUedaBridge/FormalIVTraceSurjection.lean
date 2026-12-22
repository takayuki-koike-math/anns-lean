module

public import ANNSUedaBridge.FormalIVTraceStage

/-! # ANNS IV.2.14. Recovering a jet section from sections of the closed subspace -/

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

theorem lift_open {n : ℕ} (s : Ringed.Sections (stage R n).space ((thick (ideal R) n).pre U))
    (hx : x ∈ U) :
    ∃ (V : Opens R.space) (i : V ≤ U), x ∈ V ∧ ∃ t : Ringed.Sections R.space V,
      ∀ y (hy : y ∈ V), germAt (stage R n) (U := (thick (ideal R) n).pre U)
        (x := place R n y) (i hy) s =
          finiteStalk R n (place R n y) (Tower.take _ n (germAt R hy t)) := by
  let J := thick (ideal R) n
  obtain ⟨V,i,hv,t,ht⟩ := J.section_lift s hx
  have j : J.pre V ≤ J.pre U := fun _ h => i h
  have a : J.restriction V t = (stage R n).space.presheaf.map (homOfLE j).op s :=
    Subtype.ext (funext ht)
  refine ⟨V,i,hv,t,fun y hy => ?_⟩
  exact (germAt_res j (x := place R n y) hy s).symm.trans
    ((congrArg (germAt (stage R n) (U := J.pre V) (x := place R n y) hy) a.symm).trans
      (finiteStalk_germ n (place R n y) hy t).symm)

theorem stageTrace_onto (h : IsFormal R) (k : IsCompact K) (n : ℕ) :
    Surjective (stageTrace h k n) := by
  intro z
  let a (y : R.space) (hy : y ∈ K) := (finiteStalk R n (place R n y)).symm
    (Near.ev (R := stage R n) (K := onStage R K n) (x := place R n y) hy z)
  have r : JetStage.Regular (ideal R) n (U := (⊤ : Opens K))
      (fun p => a p.val.val p.val.property) := by
    intro p
    obtain ⟨W,u,s,e⟩ := z.property
    let U := upOpen R n W
    have i : K ⊆ (U : Set R.space) := fun y hy => @u (place R n y) hy
    obtain ⟨V,j,hv,t,ht⟩ := lift_open (R := R) (n := n) (U := U) s (i p.val.property)
    refine ⟨V,t,hv,?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (V.isOpen.mem_nhds hv)]
      with y _
    intro _ b
    exact (finiteStalk R n (place R n y.val)).symm_apply_eq.mpr
      ((e (place R n y.val) y.property).trans (ht y.val b))
  refine ⟨⟨fun p => a p.val.val p.val.property,r⟩,Near.ext fun y hy => ?_⟩
  exact (finiteStalk R n y).apply_symm_apply _

def traceEquiv (h : IsFormal R) (k : IsCompact K) (n : ℕ) :
    Stage R K n ≃+* Traces R K n :=
  RingEquiv.ofBijective (stageTrace h k n)
    ⟨stageTrace_injective h k n,stageTrace_onto h k n⟩

theorem trace_natural (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (n : ℕ) (s : Stage R L n) :
    traceEquiv h k n (stageCut i n s) =
      Near.restrict (onStage_mono i n) (traceEquiv h l n s) := rfl

end Compact

end ANNS.ChapterIV.SteinLimit
