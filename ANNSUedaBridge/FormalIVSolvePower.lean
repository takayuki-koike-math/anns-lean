module

public import ANNSUedaBridge.FormalIVLiftLinear

/-! # ANNS IV.2.16. Global coefficients in the prescribed ideal power -/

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

theorem solve_power {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (v : Killed M m) (e : Framed (ideal R) U)
    {s : I → Coherence.Sec M U} (g : Spans M s) (t : Coherence.Sec M U)
    (a : ∀ y (b : y ∈ U), atGerm M b t ∈ part ((ideal R).atPoint y) (At M y) n) :
    ∃ c : I → Division.Fun R U, (∀ i, c i ∈ (ideal R).onOpen U ^ (n+1)) ∧
      linMap s c = t := by
  obtain ⟨r,f,w,l⟩ := e.powers n
  have q := product_frame (D := ideal R) (n := n) f w s g
  have ht : Killed (tail M n) m := v.sub (Powers.inc (ideal R) M n)
  obtain ⟨c,d⟩ := solve_killed u (tail_coherent h k n) ht q.lift
    (Constraint.sectionOf (Powers.condition (ideal R) M n) t a)
  apply (span_part (I := (ideal R).onOpen U) (n := n) s t).mp
  apply Submodule.smul_mono_left l
  rw [Powers.products]
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨c,?_⟩
  have b := congrArg ((Powers.inc (ideal R) M n).val.app (op U)).hom d
  simp only [map_sum,map_smul] at b
  exact b

theorem map_spans (f : M ⟶ N) [Epi f] {s : I → Coherence.Sec M U} (g : Spans M s) :
    Spans N (fun i => f.val.app (op U) (s i)) := by
  rw [spans]
  intro y u z
  obtain ⟨w,rfl⟩ := at_surjective f y z
  obtain ⟨a,rfl⟩ := (spans s).mp g y u w
  exact ⟨a,by simp only [map_sum,map_smul,atGerm_map]⟩

theorem transition_zero (h : IsFormal R) (k : LocallyFinitelyGenerated M) (d : n ≤ m)
    (z : At (level M m) x) :
    atMap (transition M d) x z = 0 ↔ z ∈ part ((ideal R).atPoint x) (At (level M m) x) n := by
  constructor
  · intro a
    obtain ⟨w,rfl⟩ := at_surjective (projection M m) x z
    have eq : atMap (projection M n) x w = 0 := by
      rw [projection,← Powers.proj_down (ideal R) M d]
      exact (TensorStalk.pointMap_comp (X := R.space.toRingedSpace)
        (projection M m) (transition M d) w).trans a
    have l := (projection_zero h k n w).mp eq
    have q : atMap (projection M m) x w ∈
        (part ((ideal R).atPoint x) (At M x) n).map (atMap (projection M m) x) :=
      ⟨w,l,rfl⟩
    rw [map_part,LinearMap.range_eq_top.mpr (at_surjective (projection M m) x)] at q
    exact q
  intro a
  have t : atMap (transition M d) x z ∈
      (part ((ideal R).atPoint x) (At (level M m) x) n).map (atMap (transition M d) x) :=
    ⟨z,a,rfl⟩
  rw [map_part] at t
  have b : atMap (transition M d) x z ∈ part ((ideal R).atPoint x) (At (level M n) x) n :=
    (smul_mono_right _ (show (atMap (transition M d) x).range ≤ ⊤ from le_top)) t
  rwa [level_killed h k n x,Submodule.mem_bot] at b

end FormalModules

end ANNS.ChapterIV.SteinLimit
