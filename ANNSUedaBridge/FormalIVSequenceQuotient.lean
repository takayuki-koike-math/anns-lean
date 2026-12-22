module

public import ANNSUedaBridge.FormalIVSequenceKernel

/-! # ANNS IV.2.16. The kernel of the map to order n is the expected power -/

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

theorem leg_kernel (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s)) (b : x ∈ U)
    (n : ℕ) (z : At (limit T) x) (w : atMap (leg T n) x z = 0) :
    z ∈ part ((ideal R).atPoint x) (At (limit T) x) n := by
  let L := LinearMap.ker (equation b s)
  have l (f : I → Division.Fun R U) (t : linMap s f = 0) : coord b f ∈ L :=
    (atGerm_sum b s f).symm.trans ((congrArg (atGerm (limit T) b) t).trans (map_zero _))
  have r : (equation b s).range = ⊤ :=
    (range_linMap _).trans (span_vals (a.spans_limit e g h) b)
  obtain ⟨c,rfl⟩ := LinearMap.range_eq_top.mp r z
  have v := a.approximate u e g b l n ((equation_read T n s b c).symm.trans w)
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp v
  rw [map_add,show equation b s p = 0 from hp,zero_add]
  have o : equation b s q ∈ (part ((ideal R).atPoint x) (I → LocalRing R x) n).map
      (equation b s) := ⟨_,hq,rfl⟩
  rw [map_part,r] at o
  exact o

theorem leg_zero (h : IsFormal R) (n : ℕ) (x : R.space) (z : At (limit T) x) :
    atMap (leg T n) x z = 0 ↔ z ∈ part ((ideal R).atPoint x) (At (limit T) x) n := by
  constructor
  · obtain ⟨V,_,b,u,e,_,s,g⟩ := a.local_frame h (U := ⊤) (x := x) trivial
    exact a.leg_kernel u e g b n z
  intro t
  have y : atMap (leg T n) x z ∈ (part ((ideal R).atPoint x) (At (limit T) x) n).map
      (atMap (leg T n) x) := ⟨_,t,rfl⟩
  have := a.leg_epi h n
  rw [map_part,LinearMap.range_eq_top.mpr (at_surjective _ _)] at y
  exact (a.killed n x).le y

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
